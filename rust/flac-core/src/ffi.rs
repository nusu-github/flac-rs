//! Optional Q4 thin audited `extern "C"` ABI boundary (`feature = "ffi"`).
//!
//! Validates every C pointer contract ONCE at entry before constructing any Rust slice:
//! 1. Non-NULL pointers.
//! 2. Alignment (`ptr.addr() % align_of::<T>() == 0`).
//! 3. Length bounds (`len <= isize::MAX / size_of::<T>()`) and address-space non-wrap (`addr.checked_add`).
//! 4. Strict-provenance pairwise non-aliasing overlap checks BEFORE any slice creation.
//! 5. FLAC parameter ranges (`order`, `shift`, slice length relationships).
//! 6. IEEE-754 `MXCSR` control bits `(mxcsr & 0xFFFF_FFC0) == 0x0000_1F80` on FP entry points
//!    (`FTZ=0, DAZ=0, RC=00 (RNE)`, all 6 exceptions masked, reserved bits zero).
//!
//! Zero panics across FFI; maps all errors to negative `i32` status codes.

use crate::CoreError;
use crate::checksum::{crc8, crc16};
use crate::fp_kernels::{
    BiquadCoeffsF32, BiquadStateF32, apply_window_f32, autocorrelate_f32, biquad_filter_f32,
    fir_dot_f32,
};
use crate::predictors::{
    MAX_FIXED_ORDER, MAX_LPC_ORDER, MAX_LPC_SHIFT, fixed_restore_signal_i32,
    lpc_compute_residual_simd, lpc_restore_signal_i32, lpc_restore_signal_i64,
};

/// Operation succeeded.
pub const FLAC_RS_OK: i32 = 0;
/// A required pointer argument was NULL.
pub const FLAC_RS_ERR_NULL: i32 = -1;
/// A length argument exceeded `isize::MAX / size_of::<T>()` or wrapped address space, or lengths mismatched.
pub const FLAC_RS_ERR_LEN: i32 = -2;
/// A pointer argument was not properly aligned for its element type.
pub const FLAC_RS_ERR_ALIGN: i32 = -3;
/// Two buffer arguments aliased / overlapped in memory illegally.
pub const FLAC_RS_ERR_ALIAS: i32 = -4;
/// A FLAC parameter (`order`, `lp_quantization`, `num_lags`, etc.) was out of valid range.
pub const FLAC_RS_ERR_PARAM: i32 = -5;
/// CPU floating-point control register `MXCSR` violated the IEEE-754 RNE/no-FTZ/no-DAZ contract.
pub const FLAC_RS_ERR_MXCSR: i32 = -6;
/// Integer arithmetic overflow (e.g. corrupt residual stream or out-of-range sample/coefficient).
pub const FLAC_RS_ERR_OVERFLOW: i32 = -7;
/// Unexpected internal error.
pub const FLAC_RS_ERR_INTERNAL: i32 = -8;

/// Mask selecting all x86-64 `MXCSR` control & reserved bits (excluding sticky status flags `bits 5:0`).
pub const MXCSR_CONTROL_MASK: u32 = 0xFFFF_FFC0;
/// Expected x86-64 `MXCSR` control state: `FTZ=0`, `RC=00 (RNE)`, all 6 exception masks = `1`, `DAZ=0`.
pub const MXCSR_EXPECTED_CONTROL: u32 = 0x0000_1F80;

/// Pure predicate checking the Option R1 IEEE-754 `MXCSR` control contract.
#[inline(always)]
pub const fn is_mxcsr_control_valid(mxcsr: u32) -> bool {
    (mxcsr & MXCSR_CONTROL_MASK) == MXCSR_EXPECTED_CONTROL
}

#[inline(always)]
fn read_mxcsr() -> u32 {
    #[cfg(target_arch = "x86_64")]
    {
        let mut mxcsr: u32 = 0;
        // SAFETY: `stmxcsr` stores the 32-bit MXCSR register into the stack-local `mxcsr`.
        unsafe {
            core::arch::asm!(
                "stmxcsr [{}]",
                in(reg) &mut mxcsr,
                options(nostack, preserves_flags),
            );
        }
        mxcsr
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        MXCSR_EXPECTED_CONTROL
    }
}

#[inline(always)]
fn check_mxcsr_control() -> Result<(), i32> {
    if is_mxcsr_control_valid(read_mxcsr()) {
        Ok(())
    } else {
        Err(FLAC_RS_ERR_MXCSR)
    }
}

/// Validates a non-ZST pointer + element count and returns its byte address half-open interval `[start, end)`.
#[inline(always)]
fn validate_range<T>(ptr: *const T, len: usize) -> Result<(usize, usize), i32> {
    if ptr.is_null() {
        return Err(FLAC_RS_ERR_NULL);
    }
    let addr = ptr.addr();
    let align = core::mem::align_of::<T>();
    if addr % align != 0 {
        return Err(FLAC_RS_ERR_ALIGN);
    }
    let elem_size = core::mem::size_of::<T>();
    if elem_size == 0 {
        return Err(FLAC_RS_ERR_INTERNAL);
    }
    let max_elems = (isize::MAX as usize) / elem_size;
    if len > max_elems {
        return Err(FLAC_RS_ERR_LEN);
    }
    let byte_len = len * elem_size;
    let end = match addr.checked_add(byte_len) {
        Some(e) => e,
        None => return Err(FLAC_RS_ERR_LEN),
    };
    Ok((addr, end))
}

/// Checks that two half-open byte ranges `[a.0, a.1)` and `[b.0, b.1)` do not overlap.
/// Zero-length ranges never overlap.
#[inline(always)]
fn check_non_overlapping(a: (usize, usize), b: (usize, usize)) -> Result<(), i32> {
    if a.0 == a.1 || b.0 == b.1 {
        return Ok(());
    }
    if a.1 <= b.0 || b.1 <= a.0 {
        Ok(())
    } else {
        Err(FLAC_RS_ERR_ALIAS)
    }
}

#[inline(always)]
fn map_core_error(err: CoreError) -> i32 {
    match err {
        CoreError::Overflow => FLAC_RS_ERR_OVERFLOW,
        CoreError::OutOfBounds => FLAC_RS_ERR_LEN,
        CoreError::InvalidFormat(_) => FLAC_RS_ERR_PARAM,
        _ => FLAC_RS_ERR_INTERNAL,
    }
}

/// Returns the raw hardware `MXCSR` register value on `x86_64` (`0x0000_1F80` on other architectures).
#[unsafe(no_mangle)]
pub extern "C" fn flac_rs_get_mxcsr() -> u32 {
    read_mxcsr()
}

/// Validates that the CPU `MXCSR` control bits satisfy `(mxcsr & 0xFFFF_FFC0) == 0x0000_1F80`.
/// Returns `FLAC_RS_OK` (0) on success or `FLAC_RS_ERR_MXCSR` (-6) on violation.
#[unsafe(no_mangle)]
pub extern "C" fn flac_rs_check_mxcsr() -> i32 {
    match check_mxcsr_control() {
        Ok(()) => FLAC_RS_OK,
        Err(code) => code,
    }
}

/// Computes FLAC CRC-8 (`0x07`) over `data[0..len]` and writes the result to `*out_crc`.
///
/// # Safety
/// `data` must be valid for reads of `len` bytes, `out_crc` must be valid for writes of 1 byte,
/// and the two memory regions must not overlap.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flac_rs_crc8(data: *const u8, len: usize, out_crc: *mut u8) -> i32 {
    let r_data = match validate_range(data, len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_out = match validate_range(out_crc as *const u8, 1) {
        Ok(r) => r,
        Err(e) => return e,
    };
    if let Err(e) = check_non_overlapping(r_data, r_out) {
        return e;
    }
    // SAFETY: Validated non-NULL, aligned, in-bounds, and non-overlapping with `out_crc`.
    let slice = unsafe { core::slice::from_raw_parts(data, len) };
    let val = crc8(slice);
    // SAFETY: Validated non-NULL, aligned, non-overlapping mutable single-byte destination.
    unsafe {
        *out_crc = val;
    }
    FLAC_RS_OK
}

/// Computes FLAC CRC-16 (`0x8005`, slice-by-8) over `data[0..len]` and writes the result to `*out_crc`.
///
/// # Safety
/// `data` must be valid for reads of `len` bytes, `out_crc` must be valid for aligned writes of `u16`,
/// and the two memory regions must not overlap.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flac_rs_crc16(data: *const u8, len: usize, out_crc: *mut u16) -> i32 {
    let r_data = match validate_range(data, len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_out = match validate_range(out_crc as *const u16, 1) {
        Ok(r) => r,
        Err(e) => return e,
    };
    if let Err(e) = check_non_overlapping(r_data, r_out) {
        return e;
    }
    // SAFETY: Validated non-NULL, aligned, in-bounds, and non-overlapping with `out_crc`.
    let slice = unsafe { core::slice::from_raw_parts(data, len) };
    let val = crc16(slice);
    // SAFETY: Validated non-NULL, 2-byte aligned, non-overlapping destination.
    unsafe {
        *out_crc = val;
    }
    FLAC_RS_OK
}

/// Computes LPC residuals (`order in 1..=32`, `lp_quantization in 0..=15`) via the verified
/// SIMD-accelerated kernel (`lpc_compute_residual_simd`).
///
/// Requires `signal_len >= order` and `residual_len == signal_len - order`.
///
/// # Safety
/// Pointers must be valid for their respective element counts and `residual` must not overlap
/// `signal` or `qlp_coeff`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flac_rs_lpc_compute_residual_i32(
    signal: *const i32,
    signal_len: usize,
    qlp_coeff: *const i32,
    order: usize,
    lp_quantization: i32,
    residual: *mut i32,
    residual_len: usize,
) -> i32 {
    if order == 0 || order > MAX_LPC_ORDER {
        return FLAC_RS_ERR_PARAM;
    }
    if lp_quantization < 0 || lp_quantization > MAX_LPC_SHIFT as i32 {
        return FLAC_RS_ERR_PARAM;
    }
    if signal_len < order || residual_len != signal_len - order {
        return FLAC_RS_ERR_LEN;
    }
    let r_sig = match validate_range(signal, signal_len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_coeff = match validate_range(qlp_coeff, order) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_res = match validate_range(residual as *const i32, residual_len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    if let Err(e) = check_non_overlapping(r_res, r_sig) {
        return e;
    }
    if let Err(e) = check_non_overlapping(r_res, r_coeff) {
        return e;
    }
    // SAFETY: All pointers validated non-NULL, aligned, in-bounds, and `residual` non-overlapping.
    let (sig_s, coeff_s, res_s) = unsafe {
        (
            core::slice::from_raw_parts(signal, signal_len),
            core::slice::from_raw_parts(qlp_coeff, order),
            core::slice::from_raw_parts_mut(residual, residual_len),
        )
    };
    match lpc_compute_residual_simd(sig_s, coeff_s, lp_quantization as u32, res_s) {
        Ok(()) => FLAC_RS_OK,
        Err(e) => map_core_error(e),
    }
}

/// Restores an `i32` signal from LPC residuals (`order in 1..=32`, `lp_quantization in 0..=15`).
///
/// `data[0..order]` contains warmup samples; `data_len` must equal `order + residual_len`.
///
/// # Safety
/// Pointers must be valid for their respective element counts and `data` must not overlap
/// `residual` or `qlp_coeff`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flac_rs_lpc_restore_i32(
    residual: *const i32,
    residual_len: usize,
    qlp_coeff: *const i32,
    order: usize,
    lp_quantization: i32,
    data: *mut i32,
    data_len: usize,
) -> i32 {
    if order == 0 || order > MAX_LPC_ORDER {
        return FLAC_RS_ERR_PARAM;
    }
    if lp_quantization < 0 || lp_quantization > MAX_LPC_SHIFT as i32 {
        return FLAC_RS_ERR_PARAM;
    }
    match order.checked_add(residual_len) {
        Some(expected) if expected == data_len => {}
        _ => return FLAC_RS_ERR_LEN,
    }
    let r_res = match validate_range(residual, residual_len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_coeff = match validate_range(qlp_coeff, order) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_data = match validate_range(data as *const i32, data_len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    if let Err(e) = check_non_overlapping(r_data, r_res) {
        return e;
    }
    if let Err(e) = check_non_overlapping(r_data, r_coeff) {
        return e;
    }
    // SAFETY: All pointers validated non-NULL, aligned, in-bounds, and `data` non-overlapping.
    let (res_s, coeff_s, data_s) = unsafe {
        (
            core::slice::from_raw_parts(residual, residual_len),
            core::slice::from_raw_parts(qlp_coeff, order),
            core::slice::from_raw_parts_mut(data, data_len),
        )
    };
    match lpc_restore_signal_i32(res_s, coeff_s, lp_quantization as u32, data_s) {
        Ok(()) => FLAC_RS_OK,
        Err(e) => map_core_error(e),
    }
}

/// Restores a 33-bit `i64` stereo side signal from LPC residuals (`order in 1..=32`, `lp_quantization in 0..=15`).
///
/// `data[0..order]` contains warmup samples; `data_len` must equal `order + residual_len`.
///
/// # Safety
/// Pointers must be valid for their respective element counts (`data` 8-byte aligned) and
/// `data` must not overlap `residual` or `qlp_coeff`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flac_rs_lpc_restore_i64(
    residual: *const i32,
    residual_len: usize,
    qlp_coeff: *const i32,
    order: usize,
    lp_quantization: i32,
    data: *mut i64,
    data_len: usize,
) -> i32 {
    if order == 0 || order > MAX_LPC_ORDER {
        return FLAC_RS_ERR_PARAM;
    }
    if lp_quantization < 0 || lp_quantization > MAX_LPC_SHIFT as i32 {
        return FLAC_RS_ERR_PARAM;
    }
    match order.checked_add(residual_len) {
        Some(expected) if expected == data_len => {}
        _ => return FLAC_RS_ERR_LEN,
    }
    let r_res = match validate_range(residual, residual_len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_coeff = match validate_range(qlp_coeff, order) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_data = match validate_range(data as *const i64, data_len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    if let Err(e) = check_non_overlapping(r_data, r_res) {
        return e;
    }
    if let Err(e) = check_non_overlapping(r_data, r_coeff) {
        return e;
    }
    // SAFETY: All pointers validated non-NULL, aligned, in-bounds, and `data` non-overlapping.
    let (res_s, coeff_s, data_s) = unsafe {
        (
            core::slice::from_raw_parts(residual, residual_len),
            core::slice::from_raw_parts(qlp_coeff, order),
            core::slice::from_raw_parts_mut(data, data_len),
        )
    };
    match lpc_restore_signal_i64(res_s, coeff_s, lp_quantization as u32, data_s) {
        Ok(()) => FLAC_RS_OK,
        Err(e) => map_core_error(e),
    }
}

/// Restores an `i32` signal from FIXED residuals (`order in 0..=4`).
///
/// `data[0..order]` contains warmup samples; `data_len` must equal `order + residual_len`.
///
/// # Safety
/// Pointers must be valid for their respective element counts and `data` must not overlap `residual`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flac_rs_fixed_restore_i32(
    residual: *const i32,
    residual_len: usize,
    order: u32,
    data: *mut i32,
    data_len: usize,
) -> i32 {
    if order > MAX_FIXED_ORDER {
        return FLAC_RS_ERR_PARAM;
    }
    let ord = order as usize;
    match ord.checked_add(residual_len) {
        Some(expected) if expected == data_len => {}
        _ => return FLAC_RS_ERR_LEN,
    }
    let r_res = match validate_range(residual, residual_len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_data = match validate_range(data as *const i32, data_len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    if let Err(e) = check_non_overlapping(r_data, r_res) {
        return e;
    }
    // SAFETY: All pointers validated non-NULL, aligned, in-bounds, and non-overlapping.
    let (res_s, data_s) = unsafe {
        (
            core::slice::from_raw_parts(residual, residual_len),
            core::slice::from_raw_parts_mut(data, data_len),
        )
    };
    match fixed_restore_signal_i32(res_s, order, data_s) {
        Ok(()) => FLAC_RS_OK,
        Err(e) => map_core_error(e),
    }
}

/// Multiplies `input[0..len]` by `window[0..len]` into `out[0..len]` (`Vec8F32` AVX2 / scalar).
/// Validates `MXCSR` control bits at entry.
///
/// # Safety
/// Pointers must be valid for `len` aligned `f32` elements and `out` must not overlap `input` or `window`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flac_rs_apply_window_f32(
    input: *const f32,
    window: *const f32,
    out: *mut f32,
    len: usize,
) -> i32 {
    if let Err(e) = check_mxcsr_control() {
        return e;
    }
    let r_in = match validate_range(input, len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_win = match validate_range(window, len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_out = match validate_range(out as *const f32, len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    if let Err(e) = check_non_overlapping(r_out, r_in) {
        return e;
    }
    if let Err(e) = check_non_overlapping(r_out, r_win) {
        return e;
    }
    // SAFETY: Validated non-NULL, aligned, in-bounds, and `out` non-overlapping.
    let (in_s, win_s, out_s) = unsafe {
        (
            core::slice::from_raw_parts(input, len),
            core::slice::from_raw_parts(window, len),
            core::slice::from_raw_parts_mut(out, len),
        )
    };
    match apply_window_f32(in_s, win_s, out_s) {
        Ok(()) => FLAC_RS_OK,
        Err(e) => map_core_error(e),
    }
}

/// Computes `autoc[0..num_lags]` over `data[0..data_len]` using explicit FMA (`Vec8F32::fmadd`).
/// Validates `MXCSR` control bits and `1 <= num_lags <= data_len` at entry.
///
/// # Safety
/// Pointers must be valid for their respective aligned `f32` counts and must not overlap.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flac_rs_autocorrelate_f32(
    data: *const f32,
    data_len: usize,
    autoc: *mut f32,
    num_lags: usize,
) -> i32 {
    if let Err(e) = check_mxcsr_control() {
        return e;
    }
    if num_lags == 0 || num_lags > data_len {
        return FLAC_RS_ERR_PARAM;
    }
    let r_data = match validate_range(data, data_len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_autoc = match validate_range(autoc as *const f32, num_lags) {
        Ok(r) => r,
        Err(e) => return e,
    };
    if let Err(e) = check_non_overlapping(r_data, r_autoc) {
        return e;
    }
    // SAFETY: Validated non-NULL, aligned, in-bounds, and non-overlapping.
    let (data_s, autoc_s) = unsafe {
        (
            core::slice::from_raw_parts(data, data_len),
            core::slice::from_raw_parts_mut(autoc, num_lags),
        )
    };
    match autocorrelate_f32(data_s, autoc_s) {
        Ok(()) => FLAC_RS_OK,
        Err(e) => map_core_error(e),
    }
}

/// Applies a Direct Form I `f32` biquad filter (`coeffs_b[3]`, `coeffs_a[2]` = `[a1, a2]`,
/// `state[4]` = `[x1, x2, y1, y2]`) to `input[0..len]`, writing `output[0..len]` and updating `state`.
/// Validates `MXCSR` control bits at entry.
///
/// # Safety
/// All pointers must be valid for their respective aligned `f32` counts, and mutable buffers
/// (`state`, `output`) must not overlap each other or any input buffer.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flac_rs_biquad_filter_f32(
    coeffs_b: *const f32,
    coeffs_a: *const f32,
    state: *mut f32,
    input: *const f32,
    output: *mut f32,
    len: usize,
) -> i32 {
    if let Err(e) = check_mxcsr_control() {
        return e;
    }
    let r_b = match validate_range(coeffs_b, 3) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_a = match validate_range(coeffs_a, 2) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_st = match validate_range(state as *const f32, 4) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_in = match validate_range(input, len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_out = match validate_range(output as *const f32, len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    for &ro in &[r_b, r_a, r_in] {
        if let Err(e) = check_non_overlapping(r_st, ro) {
            return e;
        }
        if let Err(e) = check_non_overlapping(r_out, ro) {
            return e;
        }
    }
    if let Err(e) = check_non_overlapping(r_st, r_out) {
        return e;
    }

    // SAFETY: All pointers validated non-NULL, aligned, in-bounds, and pairwise non-overlapping.
    let (b_s, a_s, st_s, in_s, out_s) = unsafe {
        (
            core::slice::from_raw_parts(coeffs_b, 3),
            core::slice::from_raw_parts(coeffs_a, 2),
            core::slice::from_raw_parts_mut(state, 4),
            core::slice::from_raw_parts(input, len),
            core::slice::from_raw_parts_mut(output, len),
        )
    };
    let coeffs = BiquadCoeffsF32 {
        b0: b_s[0],
        b1: b_s[1],
        b2: b_s[2],
        a1: a_s[0],
        a2: a_s[1],
    };
    let mut st = BiquadStateF32 {
        x1: st_s[0],
        x2: st_s[1],
        y1: st_s[2],
        y2: st_s[3],
    };
    match biquad_filter_f32(&coeffs, &mut st, in_s, out_s) {
        Ok(()) => {
            st_s[0] = st.x1;
            st_s[1] = st.x2;
            st_s[2] = st.y1;
            st_s[3] = st.y2;
            FLAC_RS_OK
        }
        Err(e) => map_core_error(e),
    }
}

/// Computes `sum_{i=0..len} history[i] * coeffs[i]` via explicit FMA (`Vec8F32::fmadd`)
/// and writes the result to `*out`. Validates `MXCSR` control bits at entry.
///
/// # Safety
/// Pointers must be valid for their respective aligned `f32` counts and `out` must not overlap
/// `history` or `coeffs`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn flac_rs_fir_dot_f32(
    history: *const f32,
    coeffs: *const f32,
    len: usize,
    out: *mut f32,
) -> i32 {
    if let Err(e) = check_mxcsr_control() {
        return e;
    }
    let r_h = match validate_range(history, len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_c = match validate_range(coeffs, len) {
        Ok(r) => r,
        Err(e) => return e,
    };
    let r_out = match validate_range(out as *const f32, 1) {
        Ok(r) => r,
        Err(e) => return e,
    };
    if let Err(e) = check_non_overlapping(r_out, r_h) {
        return e;
    }
    if let Err(e) = check_non_overlapping(r_out, r_c) {
        return e;
    }
    // SAFETY: Validated non-NULL, aligned, in-bounds, and `out` non-overlapping.
    let (h_s, c_s) = unsafe {
        (
            core::slice::from_raw_parts(history, len),
            core::slice::from_raw_parts(coeffs, len),
        )
    };
    match fir_dot_f32(h_s, c_s) {
        Ok(val) => {
            // SAFETY: Validated non-NULL, aligned, non-overlapping destination.
            unsafe {
                *out = val;
            }
            FLAC_RS_OK
        }
        Err(e) => map_core_error(e),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use core::ptr;

    #[test]
    fn test_ffi_mxcsr_validation() {
        assert_eq!(flac_rs_check_mxcsr(), FLAC_RS_OK);
        // Trigger sticky inexact flag PE (bit 5) — must still pass control check!
        let x = core::hint::black_box(1.0f32) / core::hint::black_box(3.0f32);
        assert!(x > 0.33f32);
        assert_eq!(flac_rs_check_mxcsr(), FLAC_RS_OK);
        let raw = flac_rs_get_mxcsr();
        assert!(is_mxcsr_control_valid(raw));

        // Synthetic violations: FTZ=1, DAZ=1, RC!=00, unmasked exception, reserved bit
        assert!(is_mxcsr_control_valid(0x0000_1F80));
        assert!(is_mxcsr_control_valid(0x0000_1FBF)); // all sticky flags set
        assert!(!is_mxcsr_control_valid(0x0000_9F80)); // FTZ=1
        assert!(!is_mxcsr_control_valid(0x0000_1FC0)); // DAZ=1
        assert!(!is_mxcsr_control_valid(0x0000_3F80)); // RC=01 (floor)
        assert!(!is_mxcsr_control_valid(0x0000_1F00)); // PM unmasked
        assert!(!is_mxcsr_control_valid(0x0001_1F80)); // reserved bit set
    }

    #[test]
    fn test_ffi_null_align_len_alias_guards() {
        let mut buf = [0u8; 16];
        let mut crc8_out = 0u8;
        let mut crc16_out = 0u16;

        unsafe {
            // NULL rejection
            assert_eq!(flac_rs_crc8(ptr::null(), 4, &mut crc8_out), FLAC_RS_ERR_NULL);
            assert_eq!(flac_rs_crc8(buf.as_ptr(), 4, ptr::null_mut()), FLAC_RS_ERR_NULL);

            // Misalignment rejection (u16 at guaranteed odd byte address, non-overlapping with buf)
            let mut aligned_u16_backing = [0u16; 2];
            let odd_u16 = (aligned_u16_backing.as_mut_ptr() as *mut u8).add(1) as *mut u16;
            assert_eq!(flac_rs_crc16(buf.as_ptr(), 4, odd_u16), FLAC_RS_ERR_ALIGN);

            // Oversized length rejection
            assert_eq!(
                flac_rs_crc8(buf.as_ptr(), usize::MAX, &mut crc8_out),
                FLAC_RS_ERR_LEN
            );
            let mut f_out = [0.0f32; 4];
            let max_f32_plus_1 = (isize::MAX as usize) / core::mem::size_of::<f32>() + 1;
            assert_eq!(
                flac_rs_apply_window_f32(f_out.as_ptr(), f_out.as_ptr(), f_out.as_mut_ptr(), max_f32_plus_1),
                FLAC_RS_ERR_LEN
            );

            // Aliasing / overlap rejection
            assert_eq!(
                flac_rs_crc8(buf.as_ptr(), 8, buf.as_mut_ptr().add(3)),
                FLAC_RS_ERR_ALIAS
            );
            assert_eq!(
                flac_rs_apply_window_f32(f_out.as_ptr(), f_out.as_ptr(), f_out.as_mut_ptr(), 4),
                FLAC_RS_ERR_ALIAS
            );

            // Zero-length non-aliasing accepted
            assert_eq!(
                flac_rs_apply_window_f32(f_out.as_ptr(), f_out.as_ptr(), f_out.as_mut_ptr(), 0),
                FLAC_RS_OK
            );

            // Valid CRC calls
            let msg = b"123456789";
            assert_eq!(flac_rs_crc8(msg.as_ptr(), msg.len(), &mut crc8_out), FLAC_RS_OK);
            assert_eq!(crc8_out, crc8(msg));
            assert_eq!(flac_rs_crc16(msg.as_ptr(), msg.len(), &mut crc16_out), FLAC_RS_OK);
            assert_eq!(crc16_out, crc16(msg));
        }
    }

    #[test]
    fn test_ffi_predictors_and_fp_kernels_end_to_end() {
        let signal = [100i32, 110, 125, 140, 155, 170, 185, 200, 215, 230];
        let coeffs = [2048i32, -1024];
        let mut residual = [0i32; 8];
        let mut restored = [0i32; 10];
        restored[..2].copy_from_slice(&signal[..2]);

        unsafe {
            // Bad parameter checks
            assert_eq!(
                flac_rs_lpc_compute_residual_i32(
                    signal.as_ptr(), 10, coeffs.as_ptr(), 0, 10, residual.as_mut_ptr(), 8
                ),
                FLAC_RS_ERR_PARAM
            );
            assert_eq!(
                flac_rs_lpc_compute_residual_i32(
                    signal.as_ptr(), 10, coeffs.as_ptr(), 33, 10, residual.as_mut_ptr(), 8
                ),
                FLAC_RS_ERR_PARAM
            );
            assert_eq!(
                flac_rs_lpc_compute_residual_i32(
                    signal.as_ptr(), 10, coeffs.as_ptr(), 2, -1, residual.as_mut_ptr(), 8
                ),
                FLAC_RS_ERR_PARAM
            );
            assert_eq!(
                flac_rs_lpc_compute_residual_i32(
                    signal.as_ptr(), 10, coeffs.as_ptr(), 2, 16, residual.as_mut_ptr(), 8
                ),
                FLAC_RS_ERR_PARAM
            );

            // Round-trip LPC i32
            assert_eq!(
                flac_rs_lpc_compute_residual_i32(
                    signal.as_ptr(), 10, coeffs.as_ptr(), 2, 10, residual.as_mut_ptr(), 8
                ),
                FLAC_RS_OK
            );
            assert_eq!(
                flac_rs_lpc_restore_i32(
                    residual.as_ptr(), 8, coeffs.as_ptr(), 2, 10, restored.as_mut_ptr(), 10
                ),
                FLAC_RS_OK
            );
            assert_eq!(restored, signal);

            // Round-trip LPC i64
            let mut restored64 = [0i64; 10];
            restored64[0] = signal[0] as i64;
            restored64[1] = signal[1] as i64;
            assert_eq!(
                flac_rs_lpc_restore_i64(
                    residual.as_ptr(), 8, coeffs.as_ptr(), 2, 10, restored64.as_mut_ptr(), 10
                ),
                FLAC_RS_OK
            );
            for i in 0..10 {
                assert_eq!(restored64[i], signal[i] as i64);
            }

            // FIXED restore i32
            let mut fixed_data = [10i32, 20, 0, 0];
            let fixed_res = [0i32, 0];
            assert_eq!(
                flac_rs_fixed_restore_i32(fixed_res.as_ptr(), 2, 5, fixed_data.as_mut_ptr(), 4),
                FLAC_RS_ERR_PARAM
            );
            assert_eq!(
                flac_rs_fixed_restore_i32(fixed_res.as_ptr(), 2, 2, fixed_data.as_mut_ptr(), 4),
                FLAC_RS_OK
            );
            assert_eq!(fixed_data, [10, 20, 30, 40]);

            // FP kernels via FFI
            let inp = [1.0f32, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0, 9.0];
            let win = [0.5f32; 9];
            let mut out = [0.0f32; 9];
            assert_eq!(
                flac_rs_apply_window_f32(inp.as_ptr(), win.as_ptr(), out.as_mut_ptr(), 9),
                FLAC_RS_OK
            );
            assert_eq!(out[8], 4.5f32);

            let mut autoc = [0.0f32; 4];
            assert_eq!(
                flac_rs_autocorrelate_f32(out.as_ptr(), 9, autoc.as_mut_ptr(), 4),
                FLAC_RS_OK
            );
            assert!(autoc[0] > 0.0);

            let mut dot = 0.0f32;
            assert_eq!(
                flac_rs_fir_dot_f32(inp.as_ptr(), win.as_ptr(), 9, &mut dot),
                FLAC_RS_OK
            );
            assert!((dot - 22.5f32).abs() < 1e-5);

            let b = [1.0f32, 0.0, 0.0];
            let a = [0.0f32, 0.0];
            let mut st = [0.0f32; 4];
            let mut bq_out = [0.0f32; 9];
            assert_eq!(
                flac_rs_biquad_filter_f32(
                    b.as_ptr(), a.as_ptr(), st.as_mut_ptr(), inp.as_ptr(), bq_out.as_mut_ptr(), 9
                ),
                FLAC_RS_OK
            );
            assert_eq!(bq_out, inp);
        }
    }
}

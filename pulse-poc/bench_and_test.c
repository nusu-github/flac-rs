#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <limits.h>
#include <time.h>

#include "flac_simd.h"
#include "out_c/FlacPulse.h"
#include "private/bitreader.h"
#include "private/bitwriter.h"

/* Upstream libFLAC internal predictor & BMI2 bitreader declarations */
extern FLAC__bool FLAC__bitreader_read_rice_signed_block_bmi2(FLAC__BitReader *br, int vals[], uint32_t nvals, uint32_t parameter);
extern void FLAC__fixed_compute_residual(const int32_t data[], uint32_t data_len, uint32_t order, int32_t residual[]);
extern void FLAC__fixed_restore_signal_wide(const int32_t residual[], uint32_t data_len, uint32_t order, int32_t data[]);
extern void FLAC__lpc_restore_signal_wide(const int32_t residual[], uint32_t data_len, const int32_t qlp_coeff[], uint32_t order, int lp_quantization, int32_t data[]);
extern void FLAC__lpc_compute_residual_from_qlp_coefficients(const int32_t *data, uint32_t data_len, const int32_t qlp_coeff[], uint32_t order, int lp_quantization, int32_t residual[]);
extern void FLAC__lpc_compute_residual_from_qlp_coefficients_intrin_avx2(const int32_t *data, uint32_t data_len, const int32_t qlp_coeff[], uint32_t order, int lp_quantization, int32_t residual[]);

static uint64_t rng_state = 0x123456789abcdef0ULL;
static uint32_t xorshift32(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return (uint32_t)(x >> 32);
}

static int32_t rand_range(int32_t lo, int32_t hi) {
    uint32_t span = (uint32_t)(hi - lo) + 1u;
    return lo + (int32_t)(xorshift32() % span);
}

/* Generate realistic geometric/Laplacian FLAC residual with Rice parameter `param` */
static int32_t rand_laplacian_for_param(uint32_t param) {
    /* Geometric quotient q with mean ~1 (p = 0.5 per bit), clamped to avoid huge single-sample streams */
    uint32_t q = 0;
    while ((xorshift32() & 1u) == 0u && q < 24u) q++;
    uint32_t r = (param == 0u) ? 0u : (xorshift32() & ((1u << param) - 1u));
    uint32_t u = (q << param) | r;
    int32_t half = (int32_t)(u >> 1);
    return (u & 1u) ? (-half - 1) : half;
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* Memory-backed read callback for upstream FLAC__BitReader */
typedef struct {
    const uint8_t *data;
    size_t len;
    size_t pos;
} MemStream;

static FLAC__bool mem_read_cb(FLAC__byte buffer[], size_t *bytes, void *client_data) {
    MemStream *ms = (MemStream *)client_data;
    size_t rem = ms->len - ms->pos;
    if (rem == 0) {
        *bytes = 0;
        return false;
    }
    size_t take = (*bytes < rem) ? *bytes : rem;
    memcpy(buffer, ms->data + ms->pos, take);
    ms->pos += take;
    *bytes = take;
    return true;
}

static int test_fixed_differential(void) {
    const size_t lens[] = {0, 1, 2, 3, 4, 7, 8, 9, 15, 16, 17, 63, 64, 257, 4096};
    const size_t n_lens = sizeof(lens) / sizeof(lens[0]);
    int cases = 0;

    for (uint32_t order = 0; order <= 4; order++) {
        for (size_t li = 0; li < n_lens; li++) {
            size_t len = lens[li];
            for (int trial = 0; trial < 10; trial++) {
                int32_t *orig = calloc(order + len + 16, sizeof(int32_t));
                int32_t *res  = calloc(len + 16, sizeof(int32_t));
                int32_t *ref  = calloc(order + len + 16, sizeof(int32_t));
                int32_t *got  = calloc(order + len + 16, sizeof(int32_t));

                for (size_t k = 0; k < order + len; k++) {
                    orig[k] = rand_range(-(1 << 23), (1 << 23) - 1);
                }
                FLAC__fixed_compute_residual(orig + order, (uint32_t)len, order, res);

                memcpy(ref, orig, order * sizeof(int32_t));
                memcpy(got, orig, order * sizeof(int32_t));

                FLAC__fixed_restore_signal_wide(res, (uint32_t)len, order, ref + order);
                Flac_Fixed_fixed_restore_signal_wide(res, len, order, got);

                if (memcmp(ref, got, (order + len) * sizeof(int32_t)) != 0 ||
                    memcmp(orig, got, (order + len) * sizeof(int32_t)) != 0) {
                    fprintf(stderr, "FAIL fixed_restore order=%u len=%zu trial=%d\n", order, len, trial);
                    return 1;
                }
                free(orig); free(res); free(ref); free(got);
                cases++;
            }
        }
    }
    printf("[PASS] Fixed restore differential + roundtrip test: %d cases (0 mismatches)\n", cases);
    return 0;
}

static int test_lpc_differential(void) {
    const size_t lens[] = {0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 33, 127, 512, 4096};
    const size_t n_lens = sizeof(lens) / sizeof(lens[0]);
    int cases = 0;

    for (uint32_t order = 1; order <= 32; order++) {
        for (size_t li = 0; li < n_lens; li++) {
            size_t len = lens[li];
            uint32_t shift = (uint32_t)rand_range(0, 15);
            int32_t coeffs[32];
            for (uint32_t j = 0; j < order; j++) {
                coeffs[j] = rand_range(-1024, 1024);
            }

            int32_t *orig    = calloc(order + len + 16, sizeof(int32_t));
            int32_t *res_ref = calloc(len + 16, sizeof(int32_t));
            int32_t *res_avx = calloc(len + 16, sizeof(int32_t));
            int32_t *res_pul = calloc(len + 16, sizeof(int32_t));
            int32_t *rec_ref = calloc(order + len + 16, sizeof(int32_t));
            int32_t *rec_pul = calloc(order + len + 16, sizeof(int32_t));

            for (size_t k = 0; k < order + len; k++) {
                orig[k] = rand_range(-32768, 32767);
            }

            FLAC__lpc_compute_residual_from_qlp_coefficients(orig + order, (uint32_t)len, coeffs, order, (int)shift, res_ref);
            FLAC__lpc_compute_residual_from_qlp_coefficients_intrin_avx2(orig + order, (uint32_t)len, coeffs, order, (int)shift, res_avx);
            Flac_LpcSimd_lpc_compute_residual_simd(orig, len, coeffs, order, shift, res_pul);

            if (memcmp(res_ref, res_pul, len * sizeof(int32_t)) != 0 ||
                memcmp(res_avx, res_pul, len * sizeof(int32_t)) != 0) {
                fprintf(stderr, "FAIL lpc_residual_simd order=%u shift=%u len=%zu\n", order, shift, len);
                return 1;
            }

            memcpy(rec_ref, orig, order * sizeof(int32_t));
            memcpy(rec_pul, orig, order * sizeof(int32_t));

            FLAC__lpc_restore_signal_wide(res_pul, (uint32_t)len, coeffs, order, (int)shift, rec_ref + order);
            Flac_Lpc_lpc_restore_signal_wide(res_pul, len, coeffs, order, shift, rec_pul);

            if (memcmp(rec_ref, rec_pul, (order + len) * sizeof(int32_t)) != 0 ||
                memcmp(orig, rec_pul, (order + len) * sizeof(int32_t)) != 0) {
                fprintf(stderr, "FAIL lpc_restore_wide order=%u shift=%u len=%zu\n", order, shift, len);
                return 1;
            }

            free(orig); free(res_ref); free(res_avx); free(res_pul); free(rec_ref); free(rec_pul);
            cases++;
        }
    }
    printf("[PASS] LPC SIMD residual + LPC wide restore + roundtrip test: %d cases (0 mismatches)\n", cases);
    return 0;
}

static int test_rice_differential(void) {
    const size_t lens[] = {0, 1, 2, 7, 8, 15, 16, 63, 64, 257, 4096};
    const size_t n_lens = sizeof(lens) / sizeof(lens[0]);
    int cases = 0;

    FLAC__BitWriter *bw = FLAC__bitwriter_new();
    FLAC__BitReader *br = FLAC__bitreader_new();
    if (!bw || !br || !FLAC__bitwriter_init(bw)) {
        fprintf(stderr, "FAIL init libFLAC bitwriter/bitreader\n");
        return 1;
    }

    /* 1. Sweep Rice params 0..30 (RICE + RICE2), unaligned bit offsets 0..7, block sizes 0..4096 */
    for (uint32_t param = 0; param <= 30; param++) {
        for (size_t li = 0; li < n_lens; li++) {
            size_t len = lens[li];
            uint32_t skip_bits = (uint32_t)((param + li) & 7u);
            int32_t *orig    = calloc(len + 1, sizeof(int32_t));
            int32_t *ref_c   = calloc(len + 1, sizeof(int32_t));
            int32_t *ref_bmi = calloc(len + 1, sizeof(int32_t));
            int32_t *got_pul = calloc(len + 1, sizeof(int32_t));

            for (size_t k = 0; k < len; k++) {
                if (param >= 28) {
                    /* Exercise full 32-bit range including INT32_MIN / INT32_MAX when param is large */
                    if (k == 0) orig[k] = INT32_MIN;
                    else if (k == 1) orig[k] = INT32_MAX;
                    else if (k == 2) orig[k] = 0;
                    else if (k == 3) orig[k] = -1;
                    else orig[k] = (int32_t)xorshift32();
                } else {
                    orig[k] = rand_laplacian_for_param(param);
                }
            }
            /* Inject long unary runs (> 64, > 128 zeros) into longer blocks */
            if (len >= 16 && param <= 14) {
                orig[0] = 0;
                orig[1] = -1;
                orig[2] = 1;
                orig[3] = (int32_t)(63u << param) / 2;   /* q = 63 */
                orig[4] = (int32_t)(64u << param) / 2;   /* q = 64 */
                orig[5] = -(int32_t)(65u << param) / 2;  /* q = 65 */
                orig[6] = (int32_t)(131u << param) / 2;  /* q = 131 (crosses 2x 64-bit refills) */
                orig[7] = -(int32_t)(260u << param) / 2; /* q = 260 (crosses 4x 64-bit refills) */
            }

            FLAC__bitwriter_clear(bw);
            if (skip_bits > 0) {
                uint32_t prefix = xorshift32() & ((1u << skip_bits) - 1u);
                if (!FLAC__bitwriter_write_raw_uint32(bw, prefix, skip_bits)) {
                    fprintf(stderr, "FAIL bitwriter prefix\n");
                    return 1;
                }
            }
            if (!FLAC__bitwriter_write_rice_signed_block(bw, orig, (uint32_t)len, param)) {
                fprintf(stderr, "FAIL bitwriter rice param=%u len=%zu\n", param, len);
                return 1;
            }
            size_t expected_end_bit = (size_t)FLAC__bitwriter_get_input_bits_unconsumed(bw);
            /* Write a 17-bit sentinel after the Rice block to verify exact stop bit position */
            const uint32_t sentinel = 0x15a3bu;
            FLAC__bitwriter_write_raw_uint32(bw, sentinel, 17);
            FLAC__bitwriter_zero_pad_to_byte_boundary(bw);

            const FLAC__byte *bw_buf = NULL;
            size_t bw_bytes = 0;
            FLAC__bitwriter_get_buffer(bw, &bw_buf, &bw_bytes);

            /* Copy into exact-size heap allocation (zero slack bytes -> ASan catches any 1-byte OOB!) */
            uint8_t *exact_buf = malloc(bw_bytes ? bw_bytes : 1);
            if (bw_bytes > 0) memcpy(exact_buf, bw_buf, bw_bytes);

            /* Upstream generic C BitReader */
            MemStream ms1 = { exact_buf, bw_bytes, 0 };
            FLAC__bitreader_init(br, mem_read_cb, &ms1);
            uint32_t dummy = 0;
            if (skip_bits > 0) FLAC__bitreader_read_raw_uint32(br, &dummy, skip_bits);
            if (len > 0 && !FLAC__bitreader_read_rice_signed_block(br, ref_c, (uint32_t)len, param)) {
                fprintf(stderr, "FAIL upstream C read_rice param=%u len=%zu\n", param, len);
                return 1;
            }
            uint32_t got_sent = 0;
            FLAC__bitreader_read_raw_uint32(br, &got_sent, 17);
            FLAC__bitreader_free(br);
            if (got_sent != sentinel) {
                fprintf(stderr, "FAIL upstream sentinel mismatch\n");
                return 1;
            }

            /* Upstream BMI2 BitReader */
            MemStream ms2 = { exact_buf, bw_bytes, 0 };
            FLAC__bitreader_init(br, mem_read_cb, &ms2);
            if (skip_bits > 0) FLAC__bitreader_read_raw_uint32(br, &dummy, skip_bits);
            if (len > 0 && !FLAC__bitreader_read_rice_signed_block_bmi2(br, ref_bmi, (uint32_t)len, param)) {
                fprintf(stderr, "FAIL upstream BMI2 read_rice param=%u len=%zu\n", param, len);
                return 1;
            }
            FLAC__bitreader_free(br);

            /* Verified FStar/Pulse + Custard BitReader */
            size_t bit_pos = skip_bits;
            bool ok = Flac_BitReader_read_rice_signed_block(exact_buf, bw_bytes, &bit_pos, param, len, got_pul);
            if (!ok || bit_pos != expected_end_bit) {
                fprintf(stderr, "FAIL Pulse read_rice param=%u len=%zu skip=%u ok=%d pos=%zu exp=%zu\n",
                        param, len, skip_bits, (int)ok, bit_pos, expected_end_bit);
                return 1;
            }
            if (len > 0 && (memcmp(orig, got_pul, len * sizeof(int32_t)) != 0 ||
                            memcmp(ref_c, got_pul, len * sizeof(int32_t)) != 0 ||
                            memcmp(ref_bmi, got_pul, len * sizeof(int32_t)) != 0)) {
                for (size_t k = 0; k < len; k++) {
                    if (orig[k] != got_pul[k] || ref_c[k] != got_pul[k]) {
                        fprintf(stderr, "FAIL mismatch param=%u len=%zu k=%zu orig=%d ref=%d got=%d\n",
                                param, len, k, orig[k], ref_c[k], got_pul[k]);
                        break;
                    }
                }
                return 1;
            }

            FLAC__bitwriter_release_buffer(bw);
            free(exact_buf);
            free(orig); free(ref_c); free(ref_bmi); free(got_pul);
            cases++;
        }
    }

    /* 2. Exhaustive bit-offset sweep (0..7) x params 0..14 x 5 trials */
    for (uint32_t skip_bits = 0; skip_bits < 8; skip_bits++) {
        for (uint32_t param = 0; param <= 14; param++) {
            for (int trial = 0; trial < 5; trial++) {
                size_t len = 128;
                int32_t orig[128], ref[128], got[128];
                for (size_t k = 0; k < len; k++) orig[k] = rand_laplacian_for_param(param);

                FLAC__bitwriter_clear(bw);
                if (skip_bits > 0) FLAC__bitwriter_write_raw_uint32(bw, xorshift32() & ((1u << skip_bits) - 1u), skip_bits);
                FLAC__bitwriter_write_rice_signed_block(bw, orig, (uint32_t)len, param);
                size_t exp_end = (size_t)FLAC__bitwriter_get_input_bits_unconsumed(bw);
                FLAC__bitwriter_zero_pad_to_byte_boundary(bw);

                const FLAC__byte *bw_buf = NULL;
                size_t bw_bytes = 0;
                FLAC__bitwriter_get_buffer(bw, &bw_buf, &bw_bytes);
                uint8_t *exact_buf = malloc(bw_bytes ? bw_bytes : 1);
                memcpy(exact_buf, bw_buf, bw_bytes);

                MemStream ms = { exact_buf, bw_bytes, 0 };
                FLAC__bitreader_init(br, mem_read_cb, &ms);
                uint32_t dummy = 0;
                if (skip_bits > 0) FLAC__bitreader_read_raw_uint32(br, &dummy, skip_bits);
                FLAC__bitreader_read_rice_signed_block(br, ref, (uint32_t)len, param);
                FLAC__bitreader_free(br);

                size_t bp = skip_bits;
                bool ok = Flac_BitReader_read_rice_signed_block(exact_buf, bw_bytes, &bp, param, len, got);
                if (!ok || bp != exp_end || memcmp(ref, got, sizeof(ref)) != 0 || memcmp(orig, got, sizeof(orig)) != 0) {
                    fprintf(stderr, "FAIL offset sweep skip=%u param=%u trial=%d\n", skip_bits, param, trial);
                    return 1;
                }
                FLAC__bitwriter_release_buffer(bw);
                free(exact_buf);
                cases++;
            }
        }
    }

    FLAC__bitreader_delete(br);
    FLAC__bitwriter_delete(bw);
    printf("[PASS] Rice BitReader differential test (params 0..30, offsets 0..7, INT32_MIN/MAX, long unary): %d cases (0 mismatches)\n", cases);
    return 0;
}

static int test_rice_adversarial_and_eof(void) {
    int checks = 0;

    /* 1. Exact bit-63 stop bit boundary (z == 63): 0x0000000000000001 (63 zeros + 1 stop bit), param=0 -> u=63 -> -32 */
    {
        uint8_t *exact8 = malloc(8);
        memset(exact8, 0, 7);
        exact8[7] = 0x01;
        int32_t out[1] = {0};
        size_t pos = 0;
        bool ok = Flac_BitReader_read_rice_signed_block(exact8, 8, &pos, 0, 1, out);
        if (!ok || pos != 64 || out[0] != -32) {
            fprintf(stderr, "FAIL z==63 boundary ok=%d pos=%zu out=%d\n", (int)ok, pos, out[0]);
            return 1;
        }
        /* Asking for a 2nd sample at exact EOF must return false without OOB */
        pos = 0;
        int32_t out2[2] = {0, 0};
        ok = Flac_BitReader_read_rice_signed_block(exact8, 8, &pos, 0, 2, out2);
        if (ok) {
            fprintf(stderr, "FAIL z==63 EOF check unexpectedly succeeded\n");
            return 1;
        }
        free(exact8);
        checks += 2;
    }

    /* 2. Empty buffer (0 bytes): nvals=0 succeeds, nvals=1 returns false without dereferencing buf */
    {
        uint8_t dummy = 0;
        int32_t out[1] = {0};
        size_t pos = 0;
        if (!Flac_BitReader_read_rice_signed_block(&dummy, 0, &pos, 4, 0, out) || pos != 0) {
            fprintf(stderr, "FAIL empty buffer nvals=0\n");
            return 1;
        }
        if (Flac_BitReader_read_rice_signed_block(&dummy, 0, &pos, 4, 1, out)) {
            fprintf(stderr, "FAIL empty buffer nvals=1\n");
            return 1;
        }
        checks += 2;
    }

    /* 3. Malicious unary overflow DoS: all-zero buffer with param=31 (limit=1), param=30 (limit=3), param=24 (limit=255) */
    {
        uint8_t *zeros = calloc(256, 1);
        int32_t out[1] = {0};
        const uint32_t test_params[] = {31, 30, 29, 24, 15, 0};
        for (size_t i = 0; i < sizeof(test_params) / sizeof(test_params[0]); i++) {
            size_t pos = 0;
            bool ok = Flac_BitReader_read_rice_signed_block(zeros, 256, &pos, test_params[i], 1, out);
            if (ok) {
                fprintf(stderr, "FAIL all-zero DoS param=%u unexpectedly succeeded\n", test_params[i]);
                return 1;
            }
            checks++;
        }
        /* 2 zeros + stop bit 1 with param=31 -> q=2 > limit=1 -> MUST reject overflow (not wrap uint32)! */
        zeros[0] = 0x20; /* 0010_0000 */
        size_t pos = 0;
        if (Flac_BitReader_read_rice_signed_block(zeros, 8, &pos, 31, 1, out)) {
            fprintf(stderr, "FAIL param=31 q=2 overflow not rejected!\n");
            return 1;
        }
        /* 1 zero + stop bit 1 + 31 ones with param=31 -> u=0xFFFFFFFF -> INT32_MIN! */
        uint8_t max_u32[5] = { 0x7f, 0xff, 0xff, 0xff, 0xfe }; /* 0, 1, 31x 1 = 33 bits */
        pos = 0;
        if (!Flac_BitReader_read_rice_signed_block(max_u32, 5, &pos, 31, 1, out) || pos != 33 || out[0] != INT32_MIN) {
            fprintf(stderr, "FAIL param=31 INT32_MIN decode ok=%d pos=%zu out=%d\n", (int)1, pos, out[0]);
            return 1;
        }
        free(zeros);
        checks += 2;
    }

    /* 4. Exhaustive byte-by-byte truncation of a valid 64-sample Rice block */
    {
        FLAC__BitWriter *bw = FLAC__bitwriter_new();
        FLAC__bitwriter_init(bw);
        int32_t orig[64], out[64];
        for (int k = 0; k < 64; k++) orig[k] = rand_laplacian_for_param(7);
        FLAC__bitwriter_write_rice_signed_block(bw, orig, 64, 7);
        size_t full_bits = (size_t)FLAC__bitwriter_get_input_bits_unconsumed(bw);
        FLAC__bitwriter_zero_pad_to_byte_boundary(bw);
        const FLAC__byte *bw_buf = NULL;
        size_t bw_bytes = 0;
        FLAC__bitwriter_get_buffer(bw, &bw_buf, &bw_bytes);

        size_t min_full_bytes = (full_bits + 7) / 8;
        for (size_t trunc = 0; trunc < min_full_bytes; trunc++) {
            uint8_t *tbuf = malloc(trunc ? trunc : 1);
            if (trunc > 0) memcpy(tbuf, bw_buf, trunc);
            size_t pos = 0;
            bool ok = Flac_BitReader_read_rice_signed_block(tbuf, trunc, &pos, 7, 64, out);
            if (ok) {
                fprintf(stderr, "FAIL truncated buffer (%zu < %zu bytes) unexpectedly succeeded\n", trunc, min_full_bytes);
                return 1;
            }
            free(tbuf);
            checks++;
        }
        /* Exact minimum byte count MUST succeed */
        uint8_t *ebuf = malloc(min_full_bytes);
        memcpy(ebuf, bw_buf, min_full_bytes);
        size_t pos = 0;
        bool ok = Flac_BitReader_read_rice_signed_block(ebuf, min_full_bytes, &pos, 7, 64, out);
        if (!ok || pos != full_bits || memcmp(orig, out, sizeof(orig)) != 0) {
            fprintf(stderr, "FAIL exact min_full_bytes decode\n");
            return 1;
        }
        free(ebuf);
        FLAC__bitwriter_release_buffer(bw);
        FLAC__bitwriter_delete(bw);
        checks++;
    }

    printf("[PASS] Rice adversarial / EOF / truncation / overflow DoS test: %d checks (0 failures)\n", checks);
    return 0;
}

static int test_e2e_subframe_pipeline(void) {
    /* End-to-End FLAC Subframe Pipeline:
     *   Original PCM -> upstream libFLAC LPC residual -> upstream libFLAC Rice BitWriter
     *                -> [VERIFIED Pulse BitReader] -> [VERIFIED Pulse LPC Restore]
     *                -> bit-exact original PCM!
     */
    FLAC__BitWriter *bw = FLAC__bitwriter_new();
    FLAC__bitwriter_init(bw);
    const size_t N = 4096;
    int cases = 0;

    for (uint32_t order = 1; order <= 32; order++) {
        uint32_t shift = 10;
        int32_t coeffs[32];
        /* Well-conditioned LPC filter (first tap ~1.0, higher taps decaying) */
        coeffs[0] = (int32_t)(1u << shift);
        for (uint32_t j = 1; j < order; j++) coeffs[j] = rand_range(-64, 64);

        int32_t *orig = calloc(order + N, sizeof(int32_t));
        int32_t *res_enc = calloc(N, sizeof(int32_t));
        int32_t *res_dec = calloc(N, sizeof(int32_t));
        int32_t *pcm_dec = calloc(order + N, sizeof(int32_t));

        /* Smooth correlated 16-bit audio-like waveform */
        int32_t cur = rand_range(-16000, 16000);
        for (size_t k = 0; k < order + N; k++) {
            cur += rand_range(-500, 500);
            if (cur > 32000) cur = 32000;
            if (cur < -32000) cur = -32000;
            orig[k] = cur;
        }

        /* Encode with upstream libFLAC */
        FLAC__lpc_compute_residual_from_qlp_coefficients(orig + order, (uint32_t)N, coeffs, order, (int)shift, res_enc);
        /* Choose realistic Rice parameter matching mean(|residual|) */
        uint64_t abs_sum = 0;
        for (size_t k = 0; k < N; k++) {
            int64_t v = res_enc[k];
            abs_sum += (uint64_t)(v < 0 ? -v : v);
        }
        uint64_t mean_abs = abs_sum / N;
        uint32_t rice_param = 0;
        while (rice_param < 14 && (1ULL << rice_param) < mean_abs) rice_param++;

        FLAC__bitwriter_clear(bw);
        uint32_t unaligned_start = order & 7u;
        if (unaligned_start > 0) FLAC__bitwriter_write_raw_uint32(bw, 0x5au & ((1u << unaligned_start) - 1u), unaligned_start);
        if (!FLAC__bitwriter_write_rice_signed_block(bw, res_enc, (uint32_t)N, rice_param)) {
            fprintf(stderr, "FAIL e2e bitwriter order=%u param=%u\n", order, rice_param);
            return 1;
        }
        size_t exp_end = (size_t)FLAC__bitwriter_get_input_bits_unconsumed(bw);
        FLAC__bitwriter_zero_pad_to_byte_boundary(bw);

        const FLAC__byte *bw_buf = NULL;
        size_t bw_bytes = 0;
        FLAC__bitwriter_get_buffer(bw, &bw_buf, &bw_bytes);
        uint8_t *stream = malloc(bw_bytes);
        memcpy(stream, bw_buf, bw_bytes);

        /* Decode 100% with verified FStar/Pulse + Custard C */
        size_t bit_pos = unaligned_start;
        bool ok = Flac_BitReader_read_rice_signed_block(stream, bw_bytes, &bit_pos, rice_param, N, res_dec);
        if (!ok || bit_pos != exp_end) {
            fprintf(stderr, "FAIL e2e Rice decode order=%u param=%u ok=%d pos=%zu exp=%zu\n",
                    order, rice_param, (int)ok, bit_pos, exp_end);
            return 1;
        }
        memcpy(pcm_dec, orig, order * sizeof(int32_t)); /* warm-up samples */
        Flac_Lpc_lpc_restore_signal_wide(res_dec, N, coeffs, order, shift, pcm_dec);

        if (memcmp(orig, pcm_dec, (order + N) * sizeof(int32_t)) != 0) {
            fprintf(stderr, "FAIL e2e PCM mismatch order=%u\n", order);
            return 1;
        }

        FLAC__bitwriter_release_buffer(bw);
        free(stream); free(orig); free(res_enc); free(res_dec); free(pcm_dec);
        cases++;
    }

    FLAC__bitwriter_delete(bw);
    printf("[PASS] End-to-End Subframe Pipeline (libFLAC encode -> Pulse Rice -> Pulse LPC restore): %d orders x 4096 samples (0 mismatches)\n", cases);
    return 0;
}

static void run_benchmarks(void) {
    const size_t N = 4096;
    const uint32_t ORDER = 12;
    const uint32_t SHIFT = 10;
    const int ITERS = 50000;

    int32_t coeffs[32] = {1200, -900, 700, -500, 350, -250, 180, -120, 90, -60, 40, -20};
    int32_t *data = calloc(ORDER + N + 16, sizeof(int32_t));
    int32_t *res  = calloc(N + 16, sizeof(int32_t));
    int32_t *out  = calloc(ORDER + N + 16, sizeof(int32_t));

    for (size_t k = 0; k < ORDER + N; k++) data[k] = rand_range(-32768, 32767);
    FLAC__lpc_compute_residual_from_qlp_coefficients(data + ORDER, (uint32_t)N, coeffs, ORDER, (int)SHIFT, res);
    memcpy(out, data, ORDER * sizeof(int32_t));

    volatile int32_t sink = 0;
    double t0, t1, msps;

    printf("\n=== Predictor Benchmarks (blocksize=%zu, order=%u, iters=%d) ===\n", N, ORDER, ITERS);

    /* 1. Fixed restore (order 4) */
    int32_t *fres = calloc(N + 16, sizeof(int32_t));
    FLAC__fixed_compute_residual(data + 4, (uint32_t)N, 4, fres);

    t0 = now_sec();
    for (int it = 0; it < ITERS; it++) {
        FLAC__fixed_restore_signal_wide(fres, (uint32_t)N, 4, out + 4);
        sink ^= out[4 + (it & 1023)];
    }
    t1 = now_sec();
    msps = ((double)N * ITERS) / ((t1 - t0) * 1e6);
    printf("Fixed restore (order=4)  libFLAC C (upstream)    : %8.1f M samples/s (%.3fs)\n", msps, t1 - t0);

    t0 = now_sec();
    for (int it = 0; it < ITERS; it++) {
        Flac_Fixed_fixed_restore_signal_wide(fres, N, 4, out);
        sink ^= out[4 + (it & 1023)];
    }
    t1 = now_sec();
    msps = ((double)N * ITERS) / ((t1 - t0) * 1e6);
    printf("Fixed restore (order=4)  FStar/Pulse + Custard C : %8.1f M samples/s (%.3fs)\n", msps, t1 - t0);

    /* 2. LPC restore wide (order 12) */
    t0 = now_sec();
    for (int it = 0; it < ITERS; it++) {
        FLAC__lpc_restore_signal_wide(res, (uint32_t)N, coeffs, ORDER, (int)SHIFT, out + ORDER);
        sink ^= out[ORDER + (it & 1023)];
    }
    t1 = now_sec();
    msps = ((double)N * ITERS) / ((t1 - t0) * 1e6);
    printf("LPC restore   (order=12) libFLAC C (unrolled)    : %8.1f M samples/s (%.3fs)\n", msps, t1 - t0);

    t0 = now_sec();
    for (int it = 0; it < ITERS; it++) {
        Flac_Lpc_lpc_restore_signal_wide(res, N, coeffs, ORDER, SHIFT, out);
        sink ^= out[ORDER + (it & 1023)];
    }
    t1 = now_sec();
    msps = ((double)N * ITERS) / ((t1 - t0) * 1e6);
    printf("LPC restore   (order=12) FStar/Pulse + Custard C : %8.1f M samples/s (%.3fs)\n", msps, t1 - t0);

    /* 3. LPC residual (order 12) */
    t0 = now_sec();
    for (int it = 0; it < ITERS; it++) {
        FLAC__lpc_compute_residual_from_qlp_coefficients(data + ORDER, (uint32_t)N, coeffs, ORDER, (int)SHIFT, res);
        sink ^= res[it & 1023];
    }
    t1 = now_sec();
    msps = ((double)N * ITERS) / ((t1 - t0) * 1e6);
    printf("LPC residual  (order=12) libFLAC scalar (unroll) : %8.1f M samples/s (%.3fs)\n", msps, t1 - t0);

    t0 = now_sec();
    for (int it = 0; it < ITERS; it++) {
        FLAC__lpc_compute_residual_from_qlp_coefficients_intrin_avx2(data + ORDER, (uint32_t)N, coeffs, ORDER, (int)SHIFT, res);
        sink ^= res[it & 1023];
    }
    t1 = now_sec();
    msps = ((double)N * ITERS) / ((t1 - t0) * 1e6);
    printf("LPC residual  (order=12) libFLAC AVX2 (hand)     : %8.1f M samples/s (%.3fs)\n", msps, t1 - t0);

    t0 = now_sec();
    for (int it = 0; it < ITERS; it++) {
        Flac_LpcSimd_lpc_compute_residual_simd(data, N, coeffs, ORDER, SHIFT, res);
        sink ^= res[it & 1023];
    }
    t1 = now_sec();
    msps = ((double)N * ITERS) / ((t1 - t0) * 1e6);
    printf("LPC residual  (order=12) FStar/Pulse + Custard AVX2 : %8.1f M samples/s (%.3fs)\n", msps, t1 - t0);

    /* 4. Rice BitReader Benchmarks (blocksize=4096, realistic Laplacian residuals, params 4/8/12) */
    printf("\n=== BitReader + Rice Decode Benchmarks (blocksize=%zu, 64-block continuous stream x 500 reps) ===\n", N);
    const uint32_t rice_params[] = {4, 8, 12};
    const int BLOCKS_PER_STREAM = 64;
    const int REPS = 500;
    const double total_samples = (double)N * BLOCKS_PER_STREAM * REPS;

    FLAC__BitWriter *bw = FLAC__bitwriter_new();
    FLAC__BitReader *br = FLAC__bitreader_new();
    FLAC__bitwriter_init(bw);
    int32_t *rice_src = calloc(N * BLOCKS_PER_STREAM, sizeof(int32_t));
    int32_t *rice_dst = calloc(N, sizeof(int32_t));

    for (size_t pi = 0; pi < sizeof(rice_params) / sizeof(rice_params[0]); pi++) {
        uint32_t param = rice_params[pi];
        for (size_t k = 0; k < N * BLOCKS_PER_STREAM; k++) {
            rice_src[k] = rand_laplacian_for_param(param);
        }
        FLAC__bitwriter_clear(bw);
        for (int b = 0; b < BLOCKS_PER_STREAM; b++) {
            FLAC__bitwriter_write_rice_signed_block(bw, rice_src + b * N, (uint32_t)N, param);
        }
        FLAC__bitwriter_zero_pad_to_byte_boundary(bw);
        const FLAC__byte *bw_buf = NULL;
        size_t bw_bytes = 0;
        FLAC__bitwriter_get_buffer(bw, &bw_buf, &bw_bytes);
        uint8_t *stream = malloc(bw_bytes);
        memcpy(stream, bw_buf, bw_bytes);
        FLAC__bitwriter_release_buffer(bw);

        /* Upstream libFLAC C scalar */
        MemStream ms = { stream, bw_bytes, 0 };
        FLAC__bitreader_init(br, mem_read_cb, &ms);
        t0 = now_sec();
        for (int rep = 0; rep < REPS; rep++) {
            ms.pos = 0;
            FLAC__bitreader_clear(br);
            for (int b = 0; b < BLOCKS_PER_STREAM; b++) {
                FLAC__bitreader_read_rice_signed_block(br, rice_dst, (uint32_t)N, param);
                sink ^= rice_dst[b & 1023];
            }
        }
        t1 = now_sec();
        FLAC__bitreader_free(br);
        printf("Rice decode   (param=%2u) libFLAC C (generic)     : %8.1f M samples/s (%.3fs)\n",
               param, total_samples / ((t1 - t0) * 1e6), t1 - t0);

        /* Upstream libFLAC BMI2 */
        FLAC__bitreader_init(br, mem_read_cb, &ms);
        t0 = now_sec();
        for (int rep = 0; rep < REPS; rep++) {
            ms.pos = 0;
            FLAC__bitreader_clear(br);
            for (int b = 0; b < BLOCKS_PER_STREAM; b++) {
                FLAC__bitreader_read_rice_signed_block_bmi2(br, rice_dst, (uint32_t)N, param);
                sink ^= rice_dst[b & 1023];
            }
        }
        t1 = now_sec();
        FLAC__bitreader_free(br);
        printf("Rice decode   (param=%2u) libFLAC BMI2 (hand)     : %8.1f M samples/s (%.3fs)\n",
               param, total_samples / ((t1 - t0) * 1e6), t1 - t0);

        /* Verified FStar/Pulse + Custard C */
        t0 = now_sec();
        for (int rep = 0; rep < REPS; rep++) {
            size_t bit_pos = 0;
            for (int b = 0; b < BLOCKS_PER_STREAM; b++) {
                Flac_BitReader_read_rice_signed_block(stream, bw_bytes, &bit_pos, param, N, rice_dst);
                sink ^= rice_dst[b & 1023];
            }
        }
        t1 = now_sec();
        printf("Rice decode   (param=%2u) FStar/Pulse + Custard C : %8.1f M samples/s (%.3fs)\n",
               param, total_samples / ((t1 - t0) * 1e6), t1 - t0);

        free(stream);
    }

    /* 5. End-to-End Subframe Decode Benchmark (Rice param=8 + LPC order=12) */
    printf("\n=== End-to-End Subframe Decode Benchmark (Rice param=8 + LPC order=12, blocksize=%zu) ===\n", N);
    {
        for (size_t k = 0; k < N * BLOCKS_PER_STREAM; k++) rice_src[k] = rand_laplacian_for_param(8);
        FLAC__bitwriter_clear(bw);
        for (int b = 0; b < BLOCKS_PER_STREAM; b++) {
            FLAC__bitwriter_write_rice_signed_block(bw, rice_src + b * N, (uint32_t)N, 8);
        }
        FLAC__bitwriter_zero_pad_to_byte_boundary(bw);
        const FLAC__byte *bw_buf = NULL;
        size_t bw_bytes = 0;
        FLAC__bitwriter_get_buffer(bw, &bw_buf, &bw_bytes);
        uint8_t *stream = malloc(bw_bytes);
        memcpy(stream, bw_buf, bw_bytes);
        FLAC__bitwriter_release_buffer(bw);

        MemStream ms = { stream, bw_bytes, 0 };
        FLAC__bitreader_init(br, mem_read_cb, &ms);
        t0 = now_sec();
        for (int rep = 0; rep < REPS; rep++) {
            ms.pos = 0;
            FLAC__bitreader_clear(br);
            for (int b = 0; b < BLOCKS_PER_STREAM; b++) {
                FLAC__bitreader_read_rice_signed_block_bmi2(br, rice_dst, (uint32_t)N, 8);
                FLAC__lpc_restore_signal_wide(rice_dst, (uint32_t)N, coeffs, ORDER, (int)SHIFT, out + ORDER);
                sink ^= out[ORDER + (b & 1023)];
            }
        }
        t1 = now_sec();
        FLAC__bitreader_free(br);
        printf("Subframe E2E  (p=8,o=12) libFLAC BMI2 + unrolled : %8.1f M samples/s (%.3fs)\n",
               total_samples / ((t1 - t0) * 1e6), t1 - t0);

        t0 = now_sec();
        for (int rep = 0; rep < REPS; rep++) {
            size_t bit_pos = 0;
            for (int b = 0; b < BLOCKS_PER_STREAM; b++) {
                Flac_BitReader_read_rice_signed_block(stream, bw_bytes, &bit_pos, 8, N, rice_dst);
                Flac_Lpc_lpc_restore_signal_wide(rice_dst, N, coeffs, ORDER, SHIFT, out);
                sink ^= out[ORDER + (b & 1023)];
            }
        }
        t1 = now_sec();
        printf("Subframe E2E  (p=8,o=12) FStar/Pulse + Custard C : %8.1f M samples/s (%.3fs)\n",
               total_samples / ((t1 - t0) * 1e6), t1 - t0);

        free(stream);
    }

    FLAC__bitreader_delete(br);
    FLAC__bitwriter_delete(bw);
    (void)sink;
    free(rice_src); free(rice_dst);
    free(fres); free(data); free(res); free(out);
}

int main(int argc, char **argv) {
    bool test_only = (argc > 1 && strcmp(argv[1], "--test-only") == 0);
    if (test_fixed_differential() != 0) return 1;
    if (test_lpc_differential() != 0) return 1;
    if (test_rice_differential() != 0) return 1;
    if (test_rice_adversarial_and_eof() != 0) return 1;
    if (test_e2e_subframe_pipeline() != 0) return 1;
    if (!test_only) {
        run_benchmarks();
    }
    return 0;
}

# Option R1 Standalone Gappa 1.4.1 Proof (`proofs/gappa/window_mul_f32.g`)
# Target: `flac_core::fp_kernels::apply_window_f32` (`Vec8F32::mul` / `input[i] * window[i]`)
# Reference: `SPECS.md` §6 (Apodization Windows: |w[i]| <= 1.0, half-ULP unit multiply)
#
# Proves exact IEEE-754 binary32 (RNE) half-ULP absolute rounding error bounds over BOTH:
#   1. Normalized FLAC audio domain: |x| <= 1, |w| <= 1         => |fl(x*w) - x*w| <= 2^-25
#   2. Full 24-bit PCM domain:       |x24| <= 2^23, |w| <= 1    => |fl(x24*w) - x24*w| <= 2^-2 (0.25)

@rnd = float<ieee_32, ne>;

x = rnd(x_);
w = rnd(w_);
x24 = rnd(x24_);

p_norm rnd= x * w;
M_norm = x * w;

p_pcm24 rnd= x24 * w;
M_pcm24 = x24 * w;

{
  x in [-1, 1] /\ w in [-1, 1] /\ x24 in [-8388608, 8388608]
  ->
  |p_norm - M_norm| <= 1b-25 /\
  |p_pcm24 - M_pcm24| <= 1b-2 /\
  p_norm in [-1, 1] /\
  p_pcm24 in [-8388608, 8388608]
}

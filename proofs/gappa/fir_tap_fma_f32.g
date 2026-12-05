# Option R1 Standalone Gappa 1.4.1 Proof (`proofs/gappa/fir_tap_fma_f32.g`)
# Target: `flac_core::fp_kernels::fir_dot_f32` (`Vec8F32::fmadd` / `fma_f32`)
# Reference: `SPECS.md` §6 (ReplayGain synthesis 16-tap FIR noise shapers `F44_0..F44_3`)
#
# All 4 ReplayGain 16-tap FIR tables satisfy |c_i| <= 2.891 < 4.
# For normalized error/dither history |x| <= 1, partial sum |acc| <= 16 * 4 = 64.
# Proves exact single-rounding FMA half-ULP bounds vs unfused `fl(fl(c*x) + acc)`:
#   1. First-tap / small-acc domain (|c| <= 4, |x| <= 1, |acc_first| <= 4):
#        FMA:     |fl(c*x + acc_first) - (c*x + acc_first)|     <= 2^-22
#        Unfused: |fl(fl(c*x) + acc_first) - (c*x + acc_first)| <= 3*2^-23 (50% looser)
#   2. Full 16-tap accumulator domain (|c| <= 4, |x| <= 1, |acc| <= 64):
#        FMA:     |fl(c*x + acc) - (c*x + acc)|                 <= 2^-18
#        Unfused: |fl(fl(c*x) + acc) - (c*x + acc)|             <= 33*2^-23

@rnd = float<ieee_32, ne>;

c = rnd(c_);
x = rnd(x_);
acc = rnd(acc_);
acc_first = rnd(acc_first_);

M = c * x + acc;
r_fma = rnd(c * x + acc);
cx_unfused rnd= c * x;
r_unfused rnd= cx_unfused + acc;

M_first = c * x + acc_first;
r_fma_first = rnd(c * x + acc_first);
r_unfused_first rnd= cx_unfused + acc_first;

{
  c in [-4, 4] /\ x in [-1, 1] /\ acc in [-64, 64] /\ acc_first in [-4, 4]
  ->
  |r_fma - M| <= 1b-18 /\
  |r_unfused - M| <= 33b-23 /\
  |r_fma_first - M_first| <= 1b-22 /\
  |r_unfused_first - M_first| <= 3b-23 /\
  r_fma in [-68, 68] /\
  r_fma_first in [-8, 8]
}

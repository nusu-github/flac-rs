# Option R1 Standalone Gappa 1.4.1 Proof (`proofs/gappa/autocorr_fma_f32.g`)
# Target: `flac_core::fp_kernels::autocorrelate_f32` (`Vec8F32::fmadd` / `fma_f32`)
# Reference: `SPECS.md` §6 (Windowed Autocorrelation, explicit single-rounding FMA)
#
# Proves exact half-ULP single-rounding FMA bounds AND strictly tighter error vs unfused
# `fl(fl(x * y) + acc)` over BOTH:
#   1. Unit-accumulator domain (|x|, |y|, |acc1| <= 1):
#        FMA:     |fl(x*y + acc1) - (x*y + acc1)|       <= 2^-24   (2 * 2^-25)
#        Unfused: |fl(fl(x*y) + acc1) - (x*y + acc1)|   <= 3*2^-25 (50% looser)
#   2. Full FLAC max-blocksize domain (|x|, |y| <= 1, |acc| <= 65535):
#        FMA:     |fl(x*y + acc) - (x*y + acc)|         <= 2^-9    (65536 * 2^-25)
#        Unfused: |fl(fl(x*y) + acc) - (x*y + acc)|     <= 65537 * 2^-25

@rnd = float<ieee_32, ne>;

x = rnd(x_);
y = rnd(y_);
acc1 = rnd(acc1_);
acc = rnd(acc_);

M1 = x * y + acc1;
r_fma1 = rnd(x * y + acc1);
xy_unfused rnd= x * y;
r_unfused1 rnd= xy_unfused + acc1;

M = x * y + acc;
r_fma = rnd(x * y + acc);
r_unfused rnd= xy_unfused + acc;

{
  x in [-1, 1] /\ y in [-1, 1] /\ acc1 in [-1, 1] /\ acc in [-65535, 65535]
  ->
  |r_fma1 - M1| <= 1b-24 /\
  |r_unfused1 - M1| <= 3b-25 /\
  |r_fma - M| <= 1b-9 /\
  |r_unfused - M| <= 65537b-25 /\
  r_fma1 in [-2, 2] /\
  r_fma in [-65536, 65536]
}

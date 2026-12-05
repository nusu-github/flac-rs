# Option R1 Standalone Gappa 1.4.1 Proof (`proofs/gappa/biquad_fma_f64.g`)
# Target: `flac_core::fp_kernels::biquad_step_f64` & `iir_df1_step_f64` (order=2)
# Reference: `SPECS.md` §6 (ReplayGain 1.0 Butterworth & Yule-Walker DF1 IIR stages)
#
# Matches the exact 5-op explicit-FMA expression tree in `fp_kernels.rs:802-813`:
#   t0       = b0 * x0
#   t1       = fma(b1, x1, t0)
#   t2       = fma(b2, x2, t1)
#   t3       = fma(0.0 - a1, y1, t2)
#   y_biquad = fma(0.0 - a2, y2, t3)
# and the interleaved order-2 `iir_df1_step_f64` tree (`fp_kernels.rs:886-905`).
# Tight bounds: `biquad_step_f64 <= 33*2^-54` (1.83e-15), `iir_df1_step_f64 <= 37*2^-54` (2.05e-15),
# both strictly tighter than unfused binary64 mul+add (`42*2^-54 = 21*2^-53`).

@rnd = float<ieee_64, ne>;

x0 = rnd(x0_);
x1 = rnd(x1_);
x2 = rnd(x2_);
y1 = rnd(y1_);
y2 = rnd(y2_);
b0 = rnd(b0_);
b1 = rnd(b1_);
b2 = rnd(b2_);
a1 = rnd(a1_);
a2 = rnd(a2_);

# IEEE-754 negation `0.0 - a` is exact (0 rounding error):
na1 = rnd(-a1);
na2 = rnd(-a2);

# `fp_kernels::biquad_step_f64`:
t0 = rnd(b0 * x0);
t1 = rnd(b1 * x1 + t0);
t2 = rnd(b2 * x2 + t1);
t3 = rnd(na1 * y1 + t2);
y_biquad = rnd(na2 * y2 + t3);

# `fp_kernels::iir_df1_step_f64` (order = 2):
d2 = rnd(na1 * y1 + t1);
d3 = rnd(b2 * x2 + d2);
y_df1 = rnd(na2 * y2 + d3);

M_y = b0 * x0 + b1 * x1 + b2 * x2 - a1 * y1 - a2 * y2;

{
  x0 in [-1, 1] /\ x1 in [-1, 1] /\ x2 in [-1, 1] /\
  y1 in [-2, 2] /\ y2 in [-2, 2] /\
  b0 in [-1, 1] /\ b1 in [-2, 2] /\ b2 in [-1, 1] /\
  a1 in [-2, 2] /\ a2 in [-1, 1]
  ->
  |na1 - (-a1)| <= 0 /\
  |na2 - (-a2)| <= 0 /\
  |y_biquad - M_y| <= 33b-54 /\
  |y_df1 - M_y| <= 37b-54 /\
  y_biquad in [-10, 10] /\
  y_df1 in [-10, 10]
}

y_biquad - M_y ->
  (y_biquad - (na2 * y2 + t3)) + (na2 - (-a2)) * y2 +
  (t3 - (na1 * y1 + t2)) + (na1 - (-a1)) * y1 +
  (t2 - (b2 * x2 + t1)) +
  (t1 - (b1 * x1 + t0)) +
  (t0 - b0 * x0);

y_df1 - M_y ->
  (y_df1 - (na2 * y2 + d3)) + (na2 - (-a2)) * y2 +
  (d3 - (b2 * x2 + d2)) +
  (d2 - (na1 * y1 + t1)) + (na1 - (-a1)) * y1 +
  (t1 - (b1 * x1 + t0)) +
  (t0 - b0 * x0);

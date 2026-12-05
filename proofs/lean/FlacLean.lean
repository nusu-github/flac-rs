-- Root library module for the FLAC-rs Option R1 Tier-2 Lean 4 proof suite.
-- Builds cleanly under `taskset -c 0 lake build` with `LEAN_NUM_THREADS=1`.
import FlacLean.CodecAlgebra
import FlacLean.HexConstants
import FlacLean.FpDspBounds
import FlacLean.AxiomsAudit

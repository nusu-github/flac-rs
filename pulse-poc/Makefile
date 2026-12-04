FSTAR_HOME ?= $(HOME)/.local/fstar/fstar
FSTAR      := $(FSTAR_HOME)/bin/fstar.exe
KRML       := $(FSTAR_HOME)/bin/krml
PULSE_DIR  := $(FSTAR_HOME)/lib/fstar/pulse
FLAC_LIB   ?= /tmp/flac-build/src/libFLAC/libFLAC.a

FSTAR_FLAGS := --include $(PULSE_DIR) --include . --cache_checked_modules

.PHONY: all verify extract-c extract-krml extract-rust bench clean

all: verify extract-c extract-krml extract-rust

verify: Flac.Spec.fst.checked Flac.Fixed.fst.checked Flac.Lpc.fst.checked Flac.Simd.fsti.checked Flac.LpcSimd.fst.checked Flac.BitSpec.fst.checked Flac.BitOps.fsti.checked Flac.BitReader.fst.checked Flac.All.fst.checked

%.fst.checked: %.fst
	$(FSTAR) $(FSTAR_FLAGS) $<

%.fsti.checked: %.fsti
	$(FSTAR) $(FSTAR_FLAGS) $<

Flac.Fixed.fst.checked: Flac.Spec.fst.checked
Flac.Lpc.fst.checked: Flac.Spec.fst.checked
Flac.LpcSimd.fst.checked: Flac.Spec.fst.checked Flac.Simd.fsti.checked
Flac.BitOps.fsti.checked: Flac.BitSpec.fst.checked
Flac.BitReader.fst.checked: Flac.BitSpec.fst.checked Flac.BitOps.fsti.checked
Flac.All.fst.checked: Flac.Fixed.fst.checked Flac.Lpc.fst.checked Flac.LpcSimd.fst.checked Flac.BitReader.fst.checked

extract-c: verify
	mkdir -p out_c
	$(FSTAR) --include $(PULSE_DIR) --include . \
	  --codegen C \
	  --custard_unit FlacPulse \
	  --custard_extern_type 'Flac.Simd.vec8_i32=flac_vec8_i32@flac_simd.h' \
	  --custard_entry Flac.Fixed.fixed_restore_signal_wide \
	  --custard_entry Flac.Lpc.lpc_restore_signal_wide \
	  --custard_entry Flac.LpcSimd.lpc_compute_residual_simd \
	  --custard_entry Flac.BitReader.read_rice_signed_block \
	  --odir out_c \
	  Flac.All.fst

extract-krml: verify
	mkdir -p out_krml
	$(FSTAR) --include $(PULSE_DIR) --include . \
	  --codegen KrmlC \
	  --custard_unit FlacKrml \
	  --custard_entry Flac.Fixed.fixed_restore_signal_wide \
	  --custard_entry Flac.Lpc.lpc_restore_signal_wide \
	  --odir out_krml \
	  Flac.All.fst
	$(KRML) -skip-compilation -tmpdir out_krml/c out_krml/FlacKrml.krml

extract-rust: verify
	mkdir -p out_rust
	$(FSTAR) --include $(PULSE_DIR) --include . \
	  --codegen KrmlRust \
	  --custard_entry Flac.Fixed.fixed_restore_signal_wide \
	  --custard_entry Flac.Lpc.lpc_restore_signal_wide \
	  --odir out_rust \
	  Flac.All.fst
	$(KRML) -backend rust -skip-compilation -tmpdir out_rust/rs out_rust/Custard.krml

bench: extract-c
	gcc -O3 -mavx2 -mbmi2 -mlzcnt -Wall -Wextra -I. -include flac_bitops.h -c out_c/FlacPulse.c -o out_c/FlacPulse.o
	gcc -O3 -mavx2 -mbmi2 -mlzcnt -Wall -Wextra -I. -I../include -I../src/libFLAC/include bench_and_test.c out_c/FlacPulse.o $(FLAC_LIB) -lm -o bench_and_test
	./bench_and_test

asan: extract-c
	gcc -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -mavx2 -mbmi2 -mlzcnt -Wall -Wextra -I. -include flac_bitops.h -c out_c/FlacPulse.c -o out_c/FlacPulse_asan.o
	gcc -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -mavx2 -mbmi2 -mlzcnt -Wall -Wextra -I. -I../include -I../src/libFLAC/include bench_and_test.c out_c/FlacPulse_asan.o $(FLAC_LIB) -lm -o bench_and_test_asan
	./bench_and_test_asan --test-only

clean:
	rm -rf *.checked out_c out_krml out_rust bench_and_test bench_and_test_asan

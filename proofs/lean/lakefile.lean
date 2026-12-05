import Lake
open Lake DSL

package «flac-lean» where
  packagesDir := "/home/antigravity/.cache/floatlib/.lake/packages"
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require floatlib from "/home/antigravity/.cache/floatlib"

@[default_target]
lean_lib FlacLean where
  roots := #[`FlacLean]

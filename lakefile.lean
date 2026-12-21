import Lake
open Lake DSL

package universalPinning

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "9d581dfff2e41de989072ea63abf3daf69311520"

lean_lib Pinning where
  globs := #[`Pinning.+]

lean_lib Definitions

@[default_target]
lean_lib Results

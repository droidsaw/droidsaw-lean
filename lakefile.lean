import Lake
open Lake DSL

package «droidsaw» where
  name := "droidsaw"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.29.0"

lean_lib «Droidsaw» where
  roots := #[`Droidsaw]

import Lake
open Lake DSL

package «Teorema616CotaW0GZ4C2» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema616CotaW0GZ4C2» where
  roots := #[`Teorema616CotaW0GZ4C2, `Teorema616CotaW0GZ4C2Verificado]

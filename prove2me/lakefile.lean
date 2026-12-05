import Lake
open Lake DSL

-- Mirrors the Prove2Me default environment (Lean v4.33.1, Mathlib 0df444a).
package «prove2me» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "0df444a360eaa60ab8c11dca51a86af692955474"

lean_lib Definitions where
  globs := #[.submodules `Definitions]
lean_lib Theorems where
  globs := #[.submodules `Theorems]
lean_lib Solutions where
  globs := #[.submodules `Solutions]
lean_lib Seven where
  globs := #[.submodules `Seven]

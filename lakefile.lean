import Lake

open Lake DSL

package rwre_on_general_trees where
  leanOptions := #[⟨`autoImplicit, false⟩]

require "leanprover-community" / "mathlib" from git
  "https://github.com/leanprover-community/mathlib4" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib RWRETrees where
  globs := #[`RWRETrees.*]

/-- The statements of the manuscript for trees in the sense of Mathlib, with their own definitions. -/
lean_lib StatementCheck where
  globs := #[`StatementCheck.*]

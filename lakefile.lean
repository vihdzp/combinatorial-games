import Lake
open Lake DSL

require "leanprover-community" / "mathlib"

package CombinatorialGames where
  keywords := #["math", "combinatorics", "game-theory"]
  lintDriver := "batteries/runLinter"
  builtinLint := true
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩,
    ⟨`doc.verso, true⟩,
    ⟨`doc.verso.suggestions, false⟩,
  ]

@[default_target]
lean_lib CombinatorialGames

/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Game.OrdinalSum

import CombinatorialGames.Tactic.GameCmp

set_option doc.verso.suggestions true

/-!
# Ordinal sum does not respect equivalence on the left

{given -show}`a` {given -show}`b₁ : IGame` {given -show}`b₂`
The theorem {name}`IGame.ordinalSum_right_congr` tells us that if {lean}`b₁ ≈ b₂`, then
{lean}`a ∶ b₁ ≈ a ∶ b₂` for any game {name}`a`. We show that this does not hold for the left
argument by providing an explicit counterexample. If {given (type := "IGame")}`a₁ := !{{-1} | {1}}`,
{given}`a₂ := 0`, and {given}`b := 1`, then {lean}`a₁ ≈ a₂` but {lean}`a₁ ∶ b ≉ a₂ ∶ b`.
(In fact, the LHS is equivalent to {lean}`½`, while the RHS is equivalent to {lit}`1`).
-/

public section
namespace IGame

theorem not_ordinalSum_congr_left : ∃ a₁ a₂ b : IGame, a₁ ≈ a₂ ∧ ¬ a₁ ∶ b ≈ a₂ ∶ b := by
  use !{{-1} | {1}}, 0, 1
  game_cmp

end IGame
end

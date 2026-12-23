/-
Copyright (c) 2024 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Game.IGame

import CombinatorialGames.Game.Special
import CombinatorialGames.Tactic.GameCmp

/-!
# Multiplication of game forms can't be lifted to the quotient

We show that for {given}`x₁ := ⋆`, {given (type := "IGame")}`x₂ := !{{0, -1} | {0, 1}}`, and
{given}`y := ⋆`, one has {lean}`x₁ ≈ x₂` but {lean}`x₁ * y ≉ x₂ * y`. In particular, we cannot
define the multiplication of games in general.
-/

public noncomputable section
namespace IGame

theorem mul_not_lift : ∃ x₁ x₂ y : IGame, x₁ ≈ x₂ ∧ ¬ x₁ * y ≈ x₂ * y := by
  use ⋆, !{{0, -1} | {0, 1}}, ⋆
  game_cmp

end IGame
end

/-
Copyright (c) 2026 Aaron Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Liu
-/
module

public import CombinatorialGames.Game.Special

import CombinatorialGames.Game.Specific.Nim
import CombinatorialGames.Tactic.GameCmp

set_option doc.verso.suggestions true

/-!
# Order properties of {name (full := IGame.tiny)}`tiny`

We show that {name}`IGame.tiny` does not have certain order properties.
-/

public section
namespace IGame

theorem exists_pos_fuzzy_tiny_lt : ∃ x y : IGame, 0 < x ∧ 0 < y ∧ x ‖ y ∧ ⧾x < ⧾y := by
  use ⧾⋆, ⧾0
  game_cmp

theorem exists_pos_fuzzy_tiny_equiv : ∃ x y : IGame, 0 < x ∧ 0 < y ∧ x ‖ y ∧ ⧾x ≈ ⧾y := by
  use !{{0} | {nim (.of 2)}}, !{{0} | {nim (.of 3)}}
  game_cmp

theorem exists_pos_fuzzy_tiny_fuzzy : ∃ x y : IGame, 0 < x ∧ 0 < y ∧ x ‖ y ∧ ⧾x ‖ ⧾y := by
  use ⧾↓, ⧾↓ + ⋆
  game_cmp

theorem exists_pos_lt_tiny_gt : ∃ x y : IGame, 0 < x ∧ 0 < y ∧ x < y ∧ ⧾y < ⧾x := by
  use ↑, (↑ + ↑)
  game_cmp

theorem exists_pos_lt_tiny_equiv : ∃ x y : IGame, 0 < x ∧ 0 < y ∧ x < y ∧ ⧾x ≈ ⧾y := by
  use !{{0} | {⋆}}, !{{↑} | {⋆}}
  game_cmp

end IGame
end

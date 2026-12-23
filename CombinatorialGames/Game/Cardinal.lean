/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Game.Birthday
public import CombinatorialGames.Game.Ordinal
public import Mathlib.SetTheory.Ordinal.Univ

import Mathlib.SetTheory.Cardinal.Arithmetic

set_option doc.verso.suggestions true

/-!
# Cardinality of games

We prove that the cardinalities of {name}`IGame` and {name}`Game` equal {name}`Cardinal.univ`, i.e.
the cardinality of {name}`Cardinal` or {name}`Ordinal` within the same universe.
-/

universe u

public section

namespace Cardinal

@[simp]
theorem mk_natOrdinal : #NatOrdinal.{u} = univ.{u, u + 1} := mk_ordinal

@[simp]
theorem mk_iGame : #IGame.{u} = univ.{u, u + 1} := by
  apply le_antisymm
  · trans #(⋃ o : NatOrdinal, {x : IGame | x.birthday ≤ o})
    · rw [← mk_univ]
      congr!
      aesop
    · grw [mk_iUnion_le, mk_natOrdinal, Cardinal.mul_le_max]
      simp_rw [max_le_iff, le_rfl, aleph0_lt_univ.le, true_and, and_true]
      rw [ciSup_le_iff bddAbove_of_small]
      refine fun i ↦ le_of_lt ?_
      conv_lhs => rw [← lift_id'.{u + 1, u} (#_)]
      rw [← small_iff_lift_mk_lt_univ]
      exact IGame.small_setOfPred_birthday_le i
  · rw [← mk_natOrdinal]
    exact mk_le_of_injective NatOrdinal.toIGame.injective

@[simp]
theorem mk_game : #Game.{u} = univ.{u, u + 1} := by
  apply le_antisymm
  · rw [← mk_iGame]
    exact mk_le_of_surjective Game.mk_surjective
  · rw [← mk_natOrdinal]
    exact mk_le_of_injective NatOrdinal.toGame.injective

end Cardinal
end

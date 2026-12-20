/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Game.Cardinal
public import CombinatorialGames.Surreal.Ordinal

/-!
# Cardinal of surreals

We prove that the cardinal of {name}`Surreal` equals {name}`Cardinal.univ`, i.e. the cardinal of
{name}`Cardinal` or {name}`Ordinal` within the same universe.
-/

universe u

public section

namespace Cardinal

@[simp]
theorem mk_surreal : #Surreal.{u} = univ.{u, u + 1} := by
  apply le_antisymm
  · grw [← mk_iGame, mk_le_of_surjective Surreal.mk_surjective, mk_subtype_le]
  · rw [← mk_natOrdinal]
    exact mk_le_of_injective NatOrdinal.toSurreal.injective

end Cardinal
end

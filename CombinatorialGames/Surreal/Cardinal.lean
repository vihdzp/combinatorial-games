/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Game.Cardinal
public import CombinatorialGames.Mathlib.EtaSet
public import CombinatorialGames.Surreal.Ordinal

set_option doc.verso.suggestions true

/-!
# Cardinality of surreals

We prove that the cardinality of {name}`Surreal` equals {name}`Cardinal.univ`, i.e. the cardinality
of {name}`Cardinal` or {name}`Ordinal` within the same universe.
-/

universe u

public section
open Cardinal

@[simp]
theorem Cardinal.mk_surreal : #Surreal.{u} = univ.{u, u + 1} := by
  apply le_antisymm
  · grw [← mk_iGame, mk_le_of_surjective Surreal.mk_surjective, mk_subtype_le]
  · rw [← mk_natOrdinal]
    exact mk_le_of_injective NatOrdinal.toSurreal.injective

/--
The surreal numbers are characterized as a linear order for being the unique eta set of its own
cardinal up to isomorphism.
-/
protected theorem Surreal.isEta : Order.IsEta .univ.{u, u + 1} Surreal.{u} := by
  intro s t hs ht H
  rw [← Cardinal.lift_id'.{u + 1, u} (#_), ← small_iff_lift_mk_lt_univ] at hs ht
  exact ⟨!{s | t}, fun x ↦ lt_ofSets_of_mem_left, fun x ↦ ofSets_lt_of_mem_right⟩

end

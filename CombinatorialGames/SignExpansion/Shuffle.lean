/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Mathlib.Ordinal
public import CombinatorialGames.SignExpansion.Basic

/-!
# Subshuffles

We introduce API for selecting a subset of signs out of a sign expansion (while preserving their
order), and use this to define the subset relation.

## TODO

Use this to then define additive and multiplicative subshuffles.
-/

universe u v

open Ordinal

theorem NatOrdinal.type_setOfPred_lt_withTop (x : WithTop NatOrdinal.{u}) :
    typeLT {y : NatOrdinal | y < x} = withTopPrincipalSeg.{u, u + 1} (x.map NatOrdinal.val) := by
  cases x with
  | top => exact Ordinal.type_setOfPred_lt_withTop ⊤
  | coe x => exact Ordinal.type_setOfPred_lt_withTop x.val

@[simp]
theorem _root_.WithTop.map_le_coe {α β : Type*} [Preorder α] [Preorder β] {f : α ≃o β}
    {x : WithTop α} {y : β} : x.map f ≤ y ↔ x ≤ f.symm y := by
  cases x with
  | top => simp
  | coe x => simp [f.le_symm_apply]

/-- An initial segment embedding between subsets. -/
@[simp]
def InitialSeg.interLowerSet {α : Type*} [Preorder α] (s t : Set α) (ht : IsLowerSet t) :
    (s ∩ t :) ≤i s where
  toFun x := ⟨x, x.prop.1⟩
  inj' := id fun _ ↦ by grind
  map_rel_iff' := by simp
  mem_range_of_rel' := by simp; grind [IsLowerSet]

/-- If `i ≤ j`, then `Iio i` is an initial segment of `Iio j`. -/
@[implicit_reducible, simps]
def Set.initialSegIioIioOfLE {α : Type*} [LinearOrder α] {i j : α} (h : i ≤ j) :
    Iio i ≤i Iio j where
  toFun k := ⟨k, k.property.trans_le h⟩
  inj' _ _ _ := by aesop
  map_rel_iff' := by aesop
  mem_range_of_rel' x k h := ⟨⟨k.val, (Subtype.coe_lt_coe.2 h).trans x.property⟩, rfl⟩

public noncomputable section
namespace SignExpansion

/-! ### Select signs -/

open Classical in
/-- Create a new sign expansion by selecting a subset of indices. -/
def select (x : SignExpansion.{u}) (s : Set NatOrdinal.{u}) : SignExpansion.{u} where
  sign o := if ho : lift.{u + 1} o.val < typeLT s then x <| enum (· < · : s → _) ⟨_, ho⟩ else 0
  isUpperSet_preimage_singleton_zero' := id fun a b hab ha ↦ by
    rw [Set.mem_preimage] at ha ⊢
    split_ifs with hs
    · have hab' : lift.{u + 1} a.val ≤ lift.{u + 1} b.val := by simpa
      rw [dite_eq_left (hab'.trans_lt hs)] at ha
      apply x.isUpperSet_preimage_singleton_zero _ ha
      simpa
    · rfl

theorem select_apply_of_lt {x : SignExpansion} {s : Set NatOrdinal} {o : NatOrdinal.{u}}
    (ho : lift.{u + 1} o.val < typeLT s) : x.select s o = x (enum (· < · : s → _) ⟨_, ho⟩) :=
  dite_eq_left ho

theorem select_apply_of_ge {x : SignExpansion} {s : Set NatOrdinal} {o : NatOrdinal.{u}}
    (ho : typeLT s ≤ lift.{u + 1} o.val) : x.select s o = 0 :=
  dite_eq_right ho.not_gt

private theorem enum_sep {x : SignExpansion} {s : Set NatOrdinal} (o) :
    (enum (· < · : {y ∈ s | y < x.length} → _) o).val =
      enum (· < · : s → _) ⟨o.val, o.prop.trans_le <| type_mono <| Set.sep_subset ..⟩ := by
  let f := InitialSeg.interLowerSet s {y | y < x.length}
    fun a b ha hb ↦ by grw [Set.mem_ofPred, ha]; exact hb
  change ((enum _).toInitialSeg.trans f o).val =
    ((Set.initialSegIioIioOfLE (type_mono <| Set.sep_subset ..)).trans (enum _).toInitialSeg o)
  congr
  subsingleton

theorem select_apply_of_lt' {x : SignExpansion} {s : Set NatOrdinal} {o : NatOrdinal.{u}}
    (ho : lift.{u + 1} o.val < typeLT {y ∈ s | y < x.length}) :
    x.select s o = x (enum (· < · : {y ∈ s | y < x.length} → _) ⟨_, ho⟩) := by
  rw [enum_sep]
  exact select_apply_of_lt ..

theorem select_apply_of_ge' {x : SignExpansion} {s : Set NatOrdinal} {o : NatOrdinal.{u}}
    (ho : typeLT {y ∈ s | y < x.length} ≤ lift.{u + 1} o.val) :
    x.select s o = 0 := by
  dsimp [select]
  split_ifs with ho'
  · contrapose! ho
    rw [apply_ne_zero] at ho
    let y : {y ∈ s | y < x.length} := ⟨_, by simp, ho⟩
    have ⟨z, hz⟩ : y ∈ Set.range (enum (· < ·)) := by simp
    have hz' := enum_sep z
    rw [hz] at hz'
    dsimp [y] at hz'
    rw [Subtype.val_inj, (enum _).eq_iff_eq, Subtype.mk_eq_mk] at hz'
    rw [hz']
    exact z.prop
  · rfl

theorem select_apply_eq_zero {x : SignExpansion} {s : Set NatOrdinal} {o : NatOrdinal.{u}} :
    x.select s o = 0 ↔ typeLT {y ∈ s | y < x.length} ≤ lift.{u + 1} o.val := by
  refine ⟨?_, select_apply_of_ge'⟩
  contrapose!
  intro hx
  rw [select_apply_of_lt' hx, apply_ne_zero]
  grind

theorem select_apply_ne_zero {x : SignExpansion} {s : Set NatOrdinal} {o : NatOrdinal.{u}} :
    x.select s o ≠ 0 ↔ lift.{u + 1} o.val < typeLT {y ∈ s | y < x.length} := by
  simpa using select_apply_eq_zero.not

@[simp]
theorem select_empty (x : SignExpansion) : select x ∅ = 0 := by
  ext o
  apply select_apply_of_ge
  sorry

theorem length_select (x : SignExpansion) (s : Set NatOrdinal) :
    withTopPrincipalSeg.{u, u + 1} ((x.select s).length.map NatOrdinal.val) =
      typeLT ({y ∈ s | y < x.length}) := by
  apply eq_of_forall_ge_iff
  intro o
  obtain ho | ho := lt_or_ge o univ.{u, u + 1}
  · obtain ⟨o, rfl⟩ := lt_univ.1 ho
    conv_rhs => rw [← NatOrdinal.val_of o, ← select_apply_eq_zero]
    simp [apply_eq_zero]
  · apply iff_of_true
    · grw [← ho]
      simp
    · grw [← ho, ← type_lt_natOrdinal]
      exact type_set_le _

theorem length_select_le_typeLT (x : SignExpansion) (s : Set NatOrdinal.{u}) :
    withTopPrincipalSeg.{u, u + 1} ((x.select s).length.map NatOrdinal.val) ≤ typeLT s := by
  rw [length_select]
  exact type_mono (Set.sep_subset ..)

theorem length_select_le (x : SignExpansion) (s : Set NatOrdinal.{u}) :
    (x.select s).length ≤ x.length := by
  rw [← WithTop.map_le_iff NatOrdinal.val (by simp), ← withTopPrincipalSeg.le_iff_le,
    length_select, ← NatOrdinal.type_setOfPred_lt_withTop]
  apply type_mono
  simp

/-! ### Subset relation -/

instance : HasSubset SignExpansion where
  Subset x y := ∃ s, x = y.select s

instance : HasSSubset SignExpansion where
  SSubset x y := x ⊆ y ∧ x ≠ y

theorem subset_def {x y : SignExpansion} : x ⊆ y ↔ ∃ s, x = y.select s :=
  .rfl

theorem ssubset_iff_subset_ne {x y : SignExpansion} : x ⊂ y ↔ x ⊆ y ∧ x ≠ y :=
  .rfl

/-! ### Length of pluses and minuses -/

/-- The length of the pluses of `x`. -/
def lengthPlus (x : SignExpansion) : WithTop NatOrdinal :=
  (x.select (x ⁻¹' {1})).length

theorem lengthPlus_def (x : SignExpansion) :
    withTopPrincipalSeg.{u, u + 1} ((x.select (x ⁻¹' {1})).length.map NatOrdinal.val) =
      typeLT (x ⁻¹' {1}) := by
  refine (length_select ..).trans (type_set_congr ?_)
  ext
  simp +contextual [← apply_ne_zero]

@[simp]
theorem lengthPlus_top_restrict (o : WithTop NatOrdinal) : lengthPlus (⊤ ↾ o) = o := by
  sorry

end SignExpansion

/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Mathlib.Ordinal
public import CombinatorialGames.SignExpansion.Basic
public import Mathlib.Order.Interval.Set.InitialSeg

/-!
# Subshuffles

We introduce API for selecting a subset of signs out of a sign expansion (while preserving their
order), and use this to define the subset relation.

## TODO

Use this to then define additive and multiplicative subshuffles.
-/

universe u v

open Ordinal Set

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

-- This essentially exists already in Mathlib... as a private theorem.
theorem InitialSeg.le_orderEmbedding {α β : Type*}
    [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
    (f : α ≤i β) (g : α ↪o β) (x : α) : f x ≤ g x :=
  sorry

public noncomputable section
namespace SignExpansion

/-! ### "Lifted" length -/

/--
The order type of the non-zero entries of the sign expansion.

This is similar to `SignExpansion.length`, but takes values in `Ordinal.{u + 1}` instead of
`WithTop NatOrdinal.{u}`.
-/
def liftLength (x : SignExpansion.{u}) : Ordinal.{u + 1} :=
  typeLT (x ⁻¹' {0}ᶜ)

@[simp]
theorem type_preimage_compl_zero (x : SignExpansion.{u}) : typeLT (x ⁻¹' {0}ᶜ) = x.liftLength :=
  (rfl)

theorem liftLength_le_univ (x : SignExpansion.{u}) : x.liftLength ≤ .univ.{u, u + 1} :=
  (type_set_le _).trans_eq type_lt_natOrdinal

theorem liftLength_def (x : SignExpansion) :
    x.liftLength = withTopPrincipalSeg.{u, u + 1} (x.length.map NatOrdinal.val) := by
  rw! [liftLength, preimage_compl_zero, NatOrdinal.type_setOfPred_lt_withTop]
  rfl

@[simp]
theorem liftLength_neg (x : SignExpansion) : liftLength (-x) = liftLength x := by
  simp [liftLength_def]

@[simp]
theorem liftLength_zero : liftLength 0 = 0 := by
  simp [liftLength_def]

@[simp]
theorem liftLength_bot : liftLength ⊥ = .univ.{u, u + 1} := by
  simp [liftLength_def]

@[simp]
theorem liftLength_top : liftLength ⊤ = .univ.{u, u + 1} := by
  simp [liftLength_def]

theorem liftLength_eq_smallLength (x : SignExpansion) [x.Small] :
    x.liftLength = lift.{u + 1, u} (Small.length x).val := by
  rw [liftLength_def, ← Small.coe_length, WithTop.map_coe]
  simp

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

@[simp]
theorem select_neg (x : SignExpansion) (s : Set NatOrdinal) : (-x).select s = -x.select s := by
  unfold select
  aesop

theorem select_apply_initialSeg_of_initialSeg {α : Type v} [Preorder α]
    {x : SignExpansion.{u}} {s : Set NatOrdinal}
    (f : α ≤i NatOrdinal) (g : α ≤i s) (a : α) : x.select s (f a) = x (g a) := by
  have := f.isWellOrder
  let f' : α ≤i Iio (typeLT s) :=
      ((f.trans NatOrdinal.val.toInitialSeg).trans liftInitialSeg.{u + 1, u}).codRestrict _ <| by
    intro a
    rw [InitialSeg.trans_apply, liftInitialSeg_coe, mem_Iio, InitialSeg.trans_apply,
      OrderIso.toInitialSeg_toFun, ← typein_natOrdinal, ← lift_lt.{v}, lift_typein_apply,
      ← lift_typein_apply g, lift_lt]
    exact typein_lt_type ..
  apply (dite_eq_left (f' a).prop).trans
  have hg : g = f'.trans (enum _).toInitialSeg := by subsingleton
  rw [hg]
  rfl

theorem select_apply_of_initialSeg {x : SignExpansion.{u}} {s : Set NatOrdinal}
    (f : NatOrdinal ≤i s) (a : NatOrdinal) : x.select s a = x (f a) :=
  select_apply_initialSeg_of_initialSeg (.refl _) f a

theorem select_apply_of_initialSeg_Iio {x : SignExpansion.{u}} {s : Set NatOrdinal} {o : NatOrdinal}
    (f : Iio o ≤i s) (a : Iio o) : x.select s a = x (f a) :=
  select_apply_initialSeg_of_initialSeg (principalSegIio o) f a

theorem select_range_apply (x : SignExpansion) {f : NatOrdinal → NatOrdinal}
    (hf : StrictMono f) (a : NatOrdinal) : x.select (range f) a = x (f a) :=
  select_apply_of_initialSeg hf.orderIso.toInitialSeg a

theorem select_range_Iio_apply (x : SignExpansion) {o : NatOrdinal} {f : Iio o → NatOrdinal}
    (hf : StrictMono f) (a : Iio o) : x.select (range f) a = x (f a) :=
  select_apply_of_initialSeg_Iio hf.orderIso.toInitialSeg a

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
theorem select_zero (s : Set NatOrdinal) : select 0 s = 0 := by
  ext o
  apply select_apply_of_ge'
  trans 0 <;> simp

@[simp]
theorem select_empty (x : SignExpansion) : select x ∅ = 0 := by
  ext o
  apply select_apply_of_ge
  simp

theorem select_of_preimage_subset {x : SignExpansion} {s : Set NatOrdinal} (hs : x ⁻¹' {0}ᶜ ⊆ s) :
    select x s = x := by
  ext o
  sorry

@[simp]
theorem select_univ (x : SignExpansion) : select x .univ = x :=
  select_of_preimage_subset (by simp)

@[simp]
theorem select_setOfPred_lt (x : SignExpansion) (o : WithTop NatOrdinal) :
    x.select {a | a < o} = x ↾ o := by
  sorry

@[simp]
theorem select_Iio (x : SignExpansion) (o : NatOrdinal) :
    x.select (Iio o) = x ↾ o := by
  convert select_setOfPred_lt x o
  simp

theorem liftLength_select (x : SignExpansion.{u}) (s : Set NatOrdinal) :
    (x.select s).liftLength = typeLT {y ∈ s | y < x.length} := by
  rw [liftLength_def]
  apply eq_of_forall_ge_iff
  intro o
  obtain ho | ho := lt_or_ge o Ordinal.univ.{u, u + 1}
  · obtain ⟨o, rfl⟩ := lt_univ.1 ho
    conv_rhs => rw [← NatOrdinal.val_of o, ← select_apply_eq_zero]
    simp [apply_eq_zero]
  · apply iff_of_true
    · grw [← ho]
      simp
    · grw [← ho, ← type_lt_natOrdinal]
      exact type_set_le _

theorem liftLength_select_le_type (x : SignExpansion) (s : Set NatOrdinal.{u}) :
    (x.select s).liftLength ≤ typeLT s := by
  rw [liftLength_select]
  exact type_mono (Set.sep_subset ..)

theorem length_select_le (x : SignExpansion) (s : Set NatOrdinal.{u}) :
    (x.select s).length ≤ x.length := by
  rw [← WithTop.map_le_iff NatOrdinal.val (by simp), ← withTopPrincipalSeg.le_iff_le,
    ← liftLength_def, liftLength_select, ← NatOrdinal.type_setOfPred_lt_withTop]
  apply type_mono
  simp

/-! ### Subset relation -/

instance : HasSubset SignExpansion where
  Subset x y := ∃ s, y.select s = x

theorem subset_def {x y : SignExpansion} : x ⊆ y ↔ ∃ s, y.select s = x :=
  .rfl

theorem select_subset (x : SignExpansion) (s : Set NatOrdinal) : x.select s ⊆ x :=
  ⟨s, rfl⟩

theorem trunc_subset (x : SignExpansion) (o : WithTop NatOrdinal) : x ↾ o ⊆ x :=
  ⟨_, select_setOfPred_lt x o⟩

@[simp]
theorem zero_subset {x : SignExpansion} : 0 ⊆ x :=
  ⟨∅, select_empty x⟩

@[simp]
theorem subset_refl (x : SignExpansion) : x ⊆ x :=
  ⟨_, select_univ x⟩

theorem subset_rfl {x : SignExpansion} : x ⊆ x :=
  subset_refl x

theorem length_le_of_subset {x y : SignExpansion} (h : x ⊆ y) : x.length ≤ y.length := by
  obtain ⟨s, rfl⟩ := h
  exact length_select_le y s

/-! #### Length of pluses -/

/-- The length of the pluses of `x`. -/
def lengthPlus (x : SignExpansion) : WithTop NatOrdinal :=
  (x.select (x ⁻¹' {1})).length

theorem length_select_preimage_one (x : SignExpansion) :
    (x.select (x ⁻¹' {1})).length = x.lengthPlus :=
  (rfl)

theorem type_preimage_one (x : SignExpansion) :
    typeLT (x ⁻¹' {1}) = (x.select (x ⁻¹' {1})).liftLength := by
  rw [liftLength_select]
  apply type_set_congr
  ext
  simp +contextual [← apply_ne_zero]

@[simp]
theorem lengthPlus_zero : lengthPlus 0 = 0 := by
  simp [lengthPlus]

@[simp]
theorem lengthPlus_bot_trunc (o : WithTop NatOrdinal) : lengthPlus (⊥ ↾ o) = 0 := by
  have H : (⊥ ↾ o) ⁻¹' {1} = ∅ := by aesop
  rw [lengthPlus, H, select_empty, length_zero]

@[simp]
theorem lengthPlus_bot : lengthPlus ⊥ = 0 := by
  simpa using lengthPlus_bot_trunc ⊤

@[simp]
theorem lengthPlus_top_trunc (o : WithTop NatOrdinal) : lengthPlus (⊤ ↾ o) = o := by
  rw [lengthPlus, select_of_preimage_subset]
  · simp
  · intro; aesop

@[simp]
theorem lengthPlus_top : lengthPlus ⊤ = ⊤ := by
  simpa using lengthPlus_top_trunc ⊤

/-! #### Length of minuses -/

/-- The length of the minuses of `x`. -/
def lengthMinus (x : SignExpansion) : WithTop NatOrdinal :=
  (x.select (x ⁻¹' {-1})).length

theorem length_select_preimage_neg_one (x : SignExpansion) :
    (x.select (x ⁻¹' {-1})).length = x.lengthMinus :=
  (rfl)

theorem type_preimage_neg_one (x : SignExpansion) :
    typeLT (x ⁻¹' {-1}) = (x.select (x ⁻¹' {-1})).liftLength := by
  rw [liftLength_select]
  apply type_set_congr
  ext
  simp +contextual [← apply_ne_zero]

@[simp]
theorem lengthPlus_neg (x : SignExpansion) : lengthPlus (-x) = lengthMinus x := by
  rw [lengthPlus, lengthMinus, select_neg, length_neg]
  congr 2
  ext
  simp [neg_eq_iff_eq_neg]

@[simp]
theorem lengthMinus_neg (x : SignExpansion) : lengthMinus (-x) = lengthPlus x := by
  simpa using (lengthPlus_neg (-x)).symm

@[simp]
theorem lengthMinus_zero : lengthMinus 0 = 0 := by
  simp [lengthMinus]

@[simp]
theorem lengthMinus_bot_trunc (o : WithTop NatOrdinal) : lengthMinus (⊥ ↾ o) = o := by
  rw [← neg_top, ← neg_trunc, lengthMinus_neg, lengthPlus_top_trunc]

@[simp]
theorem lengthMinus_bot : lengthMinus ⊥ = ⊤ := by
  simpa using lengthMinus_bot_trunc ⊤

@[simp]
theorem lengthMinus_top_trunc (o : WithTop NatOrdinal) : lengthMinus (⊤ ↾ o) = 0 := by
  rw [← neg_bot, ← neg_trunc, lengthMinus_neg, lengthPlus_bot_trunc]

@[simp]
theorem lengthMinus_top : lengthMinus ⊤ = 0 := by
  simpa using lengthMinus_top_trunc ⊤

/-! ### Additive shuffles -/

structure AddShuffle (x y : SignExpansion.{u}) : Type (u + 1) where
  target : SignExpansion.{u}
  shuffle : target ⁻¹' {0}ᶜ → x ⁻¹' {0}ᶜ ⊕ y ⁻¹' {0}ᶜ
  shuffle_monotone : Monotone shuffle
  target_apply (o : target ⁻¹' {0}ᶜ) :
    target o = (shuffle o).elim (⇑x ∘ Subtype.val) (⇑y ∘ Subtype.val)

def IsAddShuffle (x y z : SignExpansion) : Prop :=
  ∃ s : AddShuffle x y, s.target = z

end SignExpansion

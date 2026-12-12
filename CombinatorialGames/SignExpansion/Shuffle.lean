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

@[simp]
theorem Set.range_cast {α β : Type _} (h : α = β) : range (cast h) = univ :=
  (Equiv.cast h).range_eq_univ

theorem Set.range_subtypeMk {α β : Type*} (p : β → Prop) (f : α → β) (hf : ∀ o, p (f o)) :
    range (fun o ↦ Subtype.mk (f o) (hf o)) = (↑) ⁻¹' range f := by
  aesop

-- TODO: this is hiding some def-eq abuse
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

/-! ### Order type of support -/

theorem type_support_eq_withTopPrincipalSeg (x : SignExpansion) :
    typeLT x.support = withTopPrincipalSeg.{u, u + 1} (x.length.map NatOrdinal.val) := by
  rw! [← setOfPred_lt_length, NatOrdinal.type_setOfPred_lt_withTop]
  rfl

@[simp]
theorem lift_lt_type_support_iff {x : SignExpansion.{u}} {o : Ordinal} :
    lift.{u + 1, u} o < typeLT x.support ↔ NatOrdinal.of o < x.length := by
  rw [type_support_eq_withTopPrincipalSeg]
  generalize x.length = y
  cases y
  · simp
  · simp [NatOrdinal.of_lt_iff]

theorem type_support_eq_smallLength (x : SignExpansion) [x.Small] :
    typeLT x.support = lift.{u + 1, u} (Small.length x).val := by
  rw [type_support_eq_withTopPrincipalSeg, ← Small.coe_length, WithTop.map_coe]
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

theorem select_apply_of_lt {x : SignExpansion} {s : Set NatOrdinal} {o : NatOrdinal.{u}}
    (ho : lift.{u + 1} o.val < typeLT s) : x.select s o = x (enum (· < · : s → _) ⟨_, ho⟩) :=
  dite_eq_left ho

theorem select_apply_of_ge {x : SignExpansion} {s : Set NatOrdinal} {o : NatOrdinal.{u}}
    (ho : typeLT s ≤ lift.{u + 1} o.val) : x.select s o = 0 :=
  dite_eq_right ho.not_gt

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

theorem select_range_Iio_apply_of_lt (x : SignExpansion) {o : NatOrdinal} {f : Iio o → NatOrdinal}
    (hf : StrictMono f) (a : Iio o) : x.select (range f) a = x (f a) :=
  select_apply_of_initialSeg_Iio hf.orderIso.toInitialSeg a

theorem select_range_Iio_apply_of_ge (x : SignExpansion) {o a : NatOrdinal} {f : Iio o → NatOrdinal}
    (hf : StrictMono f) (ha : o ≤ a) : x.select (range f) a = 0 := by
  apply select_apply_of_ge
  rw [← hf.orderIso.ordinalType_congr]
  simpa

private theorem enum_inter {x : SignExpansion} {s : Set NatOrdinal} (o) :
    (enum (· < · : (s ∩ x.support :) → _) o).val =
      enum (· < · : s → _) ⟨o.val, o.prop.trans_le <| type_mono <| Set.sep_subset ..⟩ := by
  let f := InitialSeg.interLowerSet s _ x.isLowerSet_support
  change ((enum _).toInitialSeg.trans f o).val =
    ((Set.initialSegIioIioOfLE (type_mono <| Set.sep_subset ..)).trans (enum _).toInitialSeg o)
  congr
  subsingleton

private theorem select_apply_of_lt' {x : SignExpansion} {s : Set NatOrdinal} {o : NatOrdinal.{u}}
    (ho : lift.{u + 1} o.val < typeLT (s ∩ x.support :)) :
    x.select s o = x (enum (· < · : (s ∩ x.support :) → _) ⟨_, ho⟩) := by
  rw [enum_inter]
  exact select_apply_of_lt ..

private theorem select_apply_of_ge' {x : SignExpansion} {s : Set NatOrdinal} {o : NatOrdinal.{u}}
    (ho : typeLT (s ∩ x.support :) ≤ lift.{u + 1} o.val) :
    x.select s o = 0 := by
  dsimp [select]
  split_ifs with ho'
  · contrapose! ho
    rw [apply_ne_zero] at ho
    let y : (s ∩ x.support :) := ⟨_, by
      constructor; swap
      · rwa [← setOfPred_lt_length]
      · simp⟩
    have ⟨z, hz⟩ : y ∈ Set.range (enum (· < ·)) := by simp
    have hz' := enum_inter z
    rw [hz] at hz'
    dsimp [y] at hz'
    rw [Subtype.val_inj, (enum _).eq_iff_eq, Subtype.mk_eq_mk] at hz'
    rw [hz']
    exact z.prop
  · rfl

theorem select_apply_eq_zero {x : SignExpansion} {s : Set NatOrdinal} {o : NatOrdinal.{u}} :
    x.select s o = 0 ↔ typeLT (s ∩ x.support :) ≤ lift.{u + 1} o.val := by
  refine ⟨?_, select_apply_of_ge'⟩
  contrapose!
  intro hx
  rw [select_apply_of_lt' hx, ← mem_support_iff]
  grind

theorem select_apply_ne_zero {x : SignExpansion} {s : Set NatOrdinal} {o : NatOrdinal.{u}} :
    x.select s o ≠ 0 ↔ lift.{u + 1} o.val < typeLT (s ∩ x.support :) := by
  simpa using select_apply_eq_zero.not

theorem support_select (x : SignExpansion.{u}) (s : Set NatOrdinal) :
    (x.select s).support = {o | lift.{u + 1} o.val < typeLT (s ∩ x.support :)} := by
  ext o
  rw [mem_support_iff, select_apply_ne_zero, mem_ofPred]

set_option backward.isDefEq.respectTransparency.types false in
/-- Auxiliary function for proving properties about `selectFun`. -/
private def selectFunAux (x : SignExpansion.{u}) (s : Set NatOrdinal.{u}) :
    (x.select s).support ≃o Iio (typeLT (s ∩ x.support :)) :=
  ⟨.ofBijective (fun x ↦ ⟨_, select_apply_ne_zero.1 x.prop⟩) ⟨fun _ ↦ by simp, by
    intro a
    have ha : a < Ordinal.univ.{u, u + 1} := by
      apply a.prop.trans_le
      rw [← type_lt_natOrdinal]
      exact type_set_le _
    obtain ⟨b, hb⟩ := lt_univ'.1 ha
    refine ⟨⟨.of b, ?_⟩, ?_⟩
    · cases a
      simpa [select_apply_eq_zero, hb]
    · simp [hb]
  ⟩, by simp⟩

/-- An auxiliary function which tracks the original index of every sign
in the support of `x.select s`. -/
def selectFun (x : SignExpansion) (s : Set NatOrdinal) : (x.select s).support → NatOrdinal :=
  Subtype.val ∘ (selectFunAux x s).trans
    (OrderIso.ofRelIsoLT <| enum (· < · : (s ∩ x.support :) → _))

private theorem selectFun_mem' {x : SignExpansion} {s : Set NatOrdinal} (a : (x.select s).support) :
    selectFun x s a ∈ s ∩ x.support :=
  Subtype.prop _

theorem selectFun_mem {x : SignExpansion} {s : Set NatOrdinal} (a : (x.select s).support) :
    selectFun x s a ∈ s :=
  (selectFun_mem' a).1

theorem selectFun_mem_support {x : SignExpansion} {s : Set NatOrdinal} (a : (x.select s).support) :
    selectFun x s a ∈ x.support :=
  (selectFun_mem' a).2

theorem select_apply_of_mem_support {x : SignExpansion} {s : Set NatOrdinal} {o : NatOrdinal.{u}}
    (ho : o ∈ (x.select s).support) : x.select s o = x (selectFun x s ⟨o, ho⟩) :=
  select_apply_of_lt' _

theorem selectFun_strictMono {x : SignExpansion} {s : Set NatOrdinal} :
    StrictMono (selectFun x s) :=
  (Subtype.val_strictMono _).comp (OrderIso.strictMono _)

@[simp]
theorem selectFun_le_iff {x : SignExpansion} {s : Set NatOrdinal} {a b} :
    selectFun x s a ≤ selectFun x s b ↔ a ≤ b :=
  selectFun_strictMono.le_iff_le

@[simp]
theorem selectFun_lt_iff {x : SignExpansion} {s : Set NatOrdinal} {a b} :
    selectFun x s a < selectFun x s b ↔ a < b :=
  selectFun_strictMono.lt_iff_lt

@[simp]
theorem selectFun_inj {x : SignExpansion} {s : Set NatOrdinal} {a b} :
    selectFun x s a = selectFun x s b ↔ a = b :=
  selectFun_strictMono.injective.eq_iff

@[simp]
theorem range_selectFun (x : SignExpansion) (s : Set NatOrdinal) :
    range (selectFun x s) = s ∩ x.support := by
  rw [selectFun, range_comp, OrderIso.range_eq]
  grind

theorem type_support_select (x : SignExpansion.{u}) (s : Set NatOrdinal) :
    typeLT (x.select s).support = typeLT (s ∩ x.support :) := by
  simpa using (selectFunAux x s).lift_ordinalType_congr

theorem type_support_select_le_type (x : SignExpansion) (s : Set NatOrdinal.{u}) :
    typeLT (x.select s).support ≤ typeLT s := by
  rw [type_support_select]
  exact type_mono (Set.sep_subset ..)

theorem length_select_le (x : SignExpansion) (s : Set NatOrdinal.{u}) :
    (x.select s).length ≤ x.length := by
  rw [← WithTop.map_le_iff NatOrdinal.val (by simp), ← withTopPrincipalSeg.le_iff_le,
    ← type_support_eq_withTopPrincipalSeg, ← type_support_eq_withTopPrincipalSeg,
    type_support_select]
  apply type_mono
  simp

theorem type_support_select_preimage (x : SignExpansion) {s : SignType} (hs : s ≠ 0) :
    typeLT (x.select (x ⁻¹' {s})).support = typeLT (x ⁻¹' {s}) := by
  rw [type_support_select]
  apply type_set_congr
  ext
  aesop (add simp [apply_eq_zero])

private theorem support_select_inter_support {x : SignExpansion} {s : Set NatOrdinal} :
    (x.select (s ∩ x.support)).support = (x.select s).support := by
  rw! [support_select, inter_assoc, inter_self, ← support_select]
  rfl

theorem selectFun_inter_support {x : SignExpansion} {s : Set NatOrdinal}
    {o : NatOrdinal} (ho : o ∈ (x.select (s ∩ x.support)).support) :
    selectFun x (s ∩ x.support) ⟨o, ho⟩ =
      selectFun x s ⟨o, by exact support_select_inter_support ▸ ho⟩ := by
  suffices selectFun x (s ∩ x.support) =
    selectFun x s ∘ orderIsoOfEq _ _ support_select_inter_support by simp [this]
  rw [← selectFun_strictMono.range_inj_of_wellFoundedLT,
    range_selectFun, inter_assoc, inter_self, EquivLike.range_comp, range_selectFun]
  exact selectFun_strictMono.comp (OrderIso.strictMono _)

@[simp]
theorem select_inter_support {x : SignExpansion} {s : Set NatOrdinal} :
    select x (s ∩ x.support) = select x s := by
  refine support_ext support_select_inter_support fun o ho ↦ ?_
  rw [select_apply_of_mem_support ho, selectFun_inter_support ho, ← select_apply_of_mem_support]

private theorem support_select_of_subset {x : SignExpansion} {s : Set NatOrdinal}
    (hs : x.support ⊆ s) : (x.select s).support = x.support := by
  rw! [support_select, inter_eq_right.2 hs]
  simp [setOfPred_lt_length]

theorem selectFun_of_support_subset {x : SignExpansion} {s : Set NatOrdinal} (hs : x.support ⊆ s)
    {o : NatOrdinal} (ho : o ∈ (x.select s).support) : selectFun x s ⟨o, ho⟩ = o := by
  suffices x.selectFun s = Subtype.val from congrFun this _
  rw [← selectFun_strictMono.range_inj_of_wellFoundedLT (Subtype.val_strictMono _),
    range_selectFun, inter_eq_right.2 hs, Subtype.range_val, support_select_of_subset hs]

theorem select_of_support_subset {x : SignExpansion} {s : Set NatOrdinal} (hs : x.support ⊆ s) :
    select x s = x := by
  refine support_ext (support_select_of_subset hs) fun o ho ↦ ?_
  rw [select_apply_of_mem_support ho, selectFun_of_support_subset hs ho]

private theorem support_select_selectFun_image {x : SignExpansion}
    {s : Set NatOrdinal} {t : Set (x.select s).support} :
    (x.select (selectFun _ _ '' t)).support = ((x.select s).select (Subtype.val '' t)).support := by
  simp_rw [support_select]
  rw! [inter_eq_left.2, inter_eq_left.2]
  · rw [type_image selectFun_strictMono, type_image (Subtype.val_strictMono _)]
  · simp
  · rw [image_subset_iff]
    exact fun _ _ ↦ selectFun_mem_support _

theorem select_selectFun_image (x : SignExpansion)
    {s : Set NatOrdinal} (t : Set (x.select s).support) :
    x.select (selectFun _ _ '' t) = (x.select s).select (Subtype.val '' t) := by
  refine support_ext support_select_selectFun_image fun o ho ↦ ?_
  rw [select_apply_of_mem_support ho]
  suffices x.selectFun (x.selectFun s '' t) =
      fun o ↦ x.selectFun s ⟨(x.select s).selectFun (Subtype.val '' t)
        (orderIsoOfEq _ _ support_select_selectFun_image o), selectFun_mem_support _⟩ by
    rw [this, ← select_apply_of_mem_support, ← select_apply_of_mem_support]
    rfl
  rw [← selectFun_strictMono.range_inj_of_wellFoundedLT]
  · rw [range_selectFun, range_comp', Set.range_subtypeMk, Set.range_comp', EquivLike.range_eq_univ]
    simpa using! fun _ _ ↦ selectFun_mem_support _
  · refine selectFun_strictMono.comp fun _ _ _ ↦ ?_
    simpa

open Set.Notation in
theorem select_select (x : SignExpansion) (s t : Set NatOrdinal) :
    (x.select s).select t = x.select (selectFun _ _ '' (x.select s).support ↓∩ t) := by
  rw [← select_inter_support, inter_comm, select_selectFun_image, Subtype.image_preimage_coe]

@[simp]
theorem select_empty (x : SignExpansion) : select x ∅ = 0 := by
  ext o
  apply select_apply_of_ge
  simp

@[simp]
theorem select_zero (s : Set NatOrdinal) : select 0 s = 0 := by
  rw [← select_inter_support]
  simp

@[simp]
theorem select_univ (x : SignExpansion) : select x .univ = x :=
  select_of_support_subset (by simp)

@[simp]
theorem select_Iio (x : SignExpansion) (o : NatOrdinal) :
    x.select (Iio o) = x ↾ o := by
  rw [← Subtype.range_coe (s := Iio o)]
  ext a
  by_cases! ha : a < o
  · rw [select_range_Iio_apply_of_lt x (Subtype.val_strictMono _) ⟨_, ha⟩,
      Subtype.coe_mk, trunc_apply_of_coe_lt (WithTop.coe_strictMono ha)]
  · rw [select_range_Iio_apply_of_ge x (Subtype.val_strictMono _) ha,
      trunc_apply_of_le_coe (WithTop.coe_mono ha)]

@[simp]
theorem select_setOfPred_lt (x : SignExpansion) (o : WithTop NatOrdinal) :
    x.select {a | a < o} = x ↾ o := by
  cases o with
  | top => simp
  | coe o => simp_rw [WithTop.coe_lt_coe, Iio_def, select_Iio]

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

theorem subset_trans {x y z : SignExpansion} (h₁ : x ⊆ y) (h₂ : y ⊆ z) : x ⊆ z := by
  obtain ⟨s, rfl⟩ := h₁
  obtain ⟨t, rfl⟩ := h₂
  rw [select_select]
  exact select_subset ..

/-! #### Length of pluses -/

/-- The length of the pluses of `x`. -/
def lengthPlus (x : SignExpansion) : WithTop NatOrdinal :=
  (x.select (x ⁻¹' {1})).length

theorem length_select_preimage_one (x : SignExpansion) :
    (x.select (x ⁻¹' {1})).length = x.lengthPlus :=
  (rfl)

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
  rw [lengthPlus, select_of_support_subset]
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

/-! ### Additive subshuffles -/

/--
The data associated to an additive subshuffle. See `IsAddShuffle` for the predicate.

Intuitively, an additive subshuffle is the result of "intercalating" subsets out of two other sign
sequences. See Gonshor, Chapter 7.
-/
structure AddShuffle (x y : SignExpansion.{u}) : Type (u + 1) where
  /-- The target of the additive shuffle. -/
  target : SignExpansion.{u}
  /-- The additive shuffle. -/
  shuffle : target.support → x.support ⊕ y.support
  /-- A shuffle preserves the order within each component. -/
  le_of_shuffle_le {a b} : shuffle a ≤ shuffle b → a ≤ b
  /-- The target's entries are the shuffled entries of `x` and `y` -/
  target_apply (o : target.support) :
    target o = (shuffle o).elim (⇑x ∘ Subtype.val) (⇑y ∘ Subtype.val)

/-- `z.IsAddShuffle x y` means that `z` is the target of an `AddShuffle` of `x` and `y`. -/
def IsAddShuffle (z x y : SignExpansion) : Prop :=
  ∃ s : AddShuffle x y, s.target = z

theorem AddShuffle.isAddShuffle_target {x y : SignExpansion} (s : AddShuffle x y) :
    s.target.IsAddShuffle x y :=
  ⟨s, rfl⟩

theorem AddShuffle.injective_shuffle {x y : SignExpansion} (s : AddShuffle x y) :
    s.shuffle.Injective :=
  fun _ _ h ↦ (s.le_of_shuffle_le h.le).antisymm (s.le_of_shuffle_le h.ge)

/-- The trivial shuffle. -/
def AddShuffle.zero (x y : SignExpansion) : AddShuffle x y where
  target := 0
  shuffle := isEmptyElim
  le_of_shuffle_le {a} := isEmptyElim a
  target_apply := isEmptyElim

theorem IsAddShuffle.zero (x y : SignExpansion) : IsAddShuffle 0 x y :=
  ⟨.zero x y, rfl⟩

/-- Shuffle by taking only the left entries. -/
def AddShuffle.left (x y : SignExpansion) : AddShuffle x y where
  target := x
  shuffle := Sum.inl
  le_of_shuffle_le := by simp
  target_apply _ := rfl

theorem IsAddShuffle.left (x y : SignExpansion) : x.IsAddShuffle x y :=
  ⟨.left x y, rfl⟩

/-- Shuffle by taking only the right entries. -/
def AddShuffle.right (x y : SignExpansion) : AddShuffle x y where
  target := y
  shuffle := Sum.inr
  le_of_shuffle_le := by simp
  target_apply _ := rfl

theorem IsAddShuffle.right (x y : SignExpansion) : y.IsAddShuffle x y :=
  ⟨.right x y, rfl⟩

/-- Compose an additive shuffle through a strictly monotone map. -/
def AddShuffle.subset {z x y : SignExpansion} (s : AddShuffle x y)
    (f : z.support → s.target.support) (hf : StrictMono f)
    (hz : ∀ o : z.support, z o = s.target (f o)) : AddShuffle x y where
  target := z
  shuffle := s.shuffle ∘ f
  le_of_shuffle_le {a b} h := by
    by_contra! hba
    exact (hf hba).not_ge (s.le_of_shuffle_le h)
  target_apply o := by rw [Function.comp_apply, ← s.target_apply, hz]

theorem IsAddShuffle.subset {z₁ z₂ x y : SignExpansion} (hz : z₁ ⊆ z₂) (h : z₂.IsAddShuffle x y) :
    z₁.IsAddShuffle x y := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨t, rfl⟩ := hz
  exact ⟨s.subset (fun x ↦ ⟨selectFun s.target t x, selectFun_mem_support x⟩)
    (fun _ ↦ by simp) (fun o ↦ select_apply_of_mem_support o.prop), rfl⟩

proof_wanted IsAddShuffle.length_le_add {z x y : SignExpansion} (hz : z.IsAddShuffle x y) :
    z.length ≤ x.length + y.length

proof_wanted IsAddShuffle.lengthPlus_le_add {z x y : SignExpansion} (hz : z.IsAddShuffle x y) :
    z.lengthPlus ≤ x.lengthPlus + y.lengthPlus

/-! ### Multiplicative subshuffles -/

/--
The data associated to a multiplicative subshuffle. See `IsMulShuffle` for the predicate.

This is formally analogous to `AddShuffle` after replacing the sum type by a product type. See
Gonshor, Chapter 7.
-/
structure MulShuffle (x y : SignExpansion.{u}) : Type (u + 1) where
  /-- The target of the multiplicative shuffle. -/
  target : SignExpansion.{u}
  /-- The multiplicative shuffle. -/
  shuffle : target.support → x.support × y.support
  /-- A shuffle preserves the order within each component. -/
  le_of_shuffle_le {a b} : shuffle a ≤ shuffle b → a ≤ b
  /-- The target's entries are the shuffled entries of `x` and `y` -/
  target_apply (o : target.support) : target o = x (shuffle o).1 * y (shuffle o).2

/-- `z.IsMulShuffle x y` means that `z` is the target of a `MulShuffle` of `x` and `y`. -/
def IsMulShuffle (z x y : SignExpansion) : Prop :=
  ∃ s : MulShuffle x y, s.target = z

theorem MulShuffle.isMulShuffle_target {x y : SignExpansion} (s : MulShuffle x y) :
    s.target.IsMulShuffle x y :=
  ⟨s, rfl⟩

theorem MulShuffle.injective_shuffle {x y : SignExpansion} (s : MulShuffle x y) :
    s.shuffle.Injective :=
  fun _ _ h ↦ (s.le_of_shuffle_le h.le).antisymm (s.le_of_shuffle_le h.ge)

/-- The trivial shuffle. -/
def MulShuffle.zero (x y : SignExpansion) : AddShuffle x y where
  target := 0
  shuffle := isEmptyElim
  le_of_shuffle_le {a} := isEmptyElim a
  target_apply := isEmptyElim

theorem IsMulShuffle.zero (x y : SignExpansion) : IsAddShuffle 0 x y :=
  ⟨.zero x y, rfl⟩

/-- Compose a multiplicative shuffle through a strictly monotone map. -/
def MulShuffle.subset {z x y : SignExpansion} (s : MulShuffle x y)
    (f : z.support → s.target.support) (hf : StrictMono f)
    (hz : ∀ o : z.support, z o = s.target (f o)) : MulShuffle x y where
  target := z
  shuffle := s.shuffle ∘ f
  le_of_shuffle_le {a b} h := by
    by_contra! hba
    exact (hf hba).not_ge (s.le_of_shuffle_le h)
  target_apply o := by rw [Function.comp_apply, ← s.target_apply, hz]

theorem IsMulShuffle.subset {z₁ z₂ x y : SignExpansion} (hz : z₁ ⊆ z₂) (h : z₂.IsMulShuffle x y) :
    z₁.IsMulShuffle x y := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨t, rfl⟩ := hz
  exact ⟨s.subset (fun x ↦ ⟨selectFun s.target t x, selectFun_mem_support x⟩)
    (fun _ ↦ by simp) (fun o ↦ select_apply_of_mem_support o.prop), rfl⟩

/-
-- Missing the `Mathlib.Algebra.Order.Ring.WithTop` import to state this.

proof_wanted IsMulShuffle.length_le_mul {z x y : SignExpansion} (hz : z.IsMulShuffle x y) :
    z.length ≤ x.length * y.length
-/

end SignExpansion

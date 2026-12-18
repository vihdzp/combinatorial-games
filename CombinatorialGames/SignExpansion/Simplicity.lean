/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.SignExpansion.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop

import CombinatorialGames.Mathlib.WithTop

/-!
# Simplicity relation

We define the simplicity relation on sign sequences, i.e. the relation where `x ≤ y` iff `x` is an
initial segment of `y`. In the literature, this is variously denoted as `x ≤ₛ y` or `x ⊑ y`. We also
define supremum and infimum operators.

## Implementation notes

Sign sequences already have a linear ordering given by the lexicographic ordering. Since we can't
define two separate `PartialOrder` instances on the same type, we instead create a type alias
`Simpllicity`, and declare the simplicity ordering on that.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false in
theorem Pi.cmp_toLex_of_minimal {α β : Type*} [LinearOrder α] [WellFoundedLT α] [LinearOrder β]
    {x y : Lex (α → β)} {i : α} (hi : Minimal (fun i ↦ x i ≠ y i) i) :
    cmp (x i) (y i) = cmp x y := by
  obtain hi' | hi' := hi.1.lt_or_gt
  · rw [hi'.cmp_eq_lt, eq_comm, cmp_eq_lt_iff]
    refine ⟨i, fun j hj ↦ ?_, hi'⟩
    simpa using hi.not_prop_of_lt hj
  · rw [hi'.cmp_eq_gt, eq_comm, cmp_eq_gt_iff]
    refine ⟨i, fun j hj ↦ .symm ?_, hi'⟩
    simpa using hi.not_prop_of_lt hj

@[simp]
theorem Function.isConstOn_pair {α β : Type*} {f : α → β} {x y : α} :
    f.IsConstOn {x, y} ↔ f x = f y := by
  simp +contextual [Function.IsConstOn]

theorem Function.exists_apply_ne_of_not_isConstOn {α β : Type*} {f : α → β} {s : Set α}
    (hf : ¬ f.IsConstOn s) (y : β) : ∃ x ∈ s, f x ≠ y := by
  contrapose! hf
  intro a ha b hb
  rw [hf a ha, hf b hb]

@[simp] theorem SignType.bot_eq_neg_one : (⊥ : SignType) = -1 := rfl
@[simp] theorem SignType.top_eq_one : (⊤ : SignType) = 1 := rfl

open SignExpansion

/-! ## Type alias -/

/-- A type alias for `SignExpansion`, endowed with the simplicity ordering. -/
def Simplicity : Type _ := SignExpansion
deriving Inhabited

namespace Simplicity

/-- The identity function between `SignExpansion` and `Simplicity`. -/
def of : SignExpansion ≃ Simplicity := Equiv.refl _

/-- The identity function between `Simplicity` and `SignExpansion`. -/
def val : Simplicity ≃ SignExpansion := Equiv.refl _

@[simp, grind =] theorem of_val (x) : of (val x) = x := rfl
@[simp, grind =] theorem val_of (x) : val (of x) = x := rfl

instance : Bot Simplicity := ⟨of 0⟩

@[simp, grind =] theorem of_zero : of 0 = ⊥ := rfl
@[simp, grind =] theorem val_bot : val ⊥ = 0 := rfl

instance : FunLike Simplicity NatOrdinal SignType where
  coe x := x.val
  coe_injective _ := by simp

@[simp, grind =] theorem val_apply (x o) : val x o = x o := rfl
@[simp, grind =] theorem of_apply (x o) : of x o = x o := rfl

@[simp, grind =] theorem coe_bot : ⇑(⊥ : Simplicity) = 0 := rfl
theorem bot_apply (o) : (⊥ : Simplicity) o = 0 := rfl

@[ext]
protected theorem ext {x y : Simplicity} (hxy : ∀ o, x o = y o) : x = y :=
  DFunLike.coe_injective (funext hxy)

/-- A recursor for `Simplicity`. Use as `cases x`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
protected def ind {motive : Simplicity → Sort*} (of : ∀ a, motive (of a)) (a) : motive a :=
  of a.val

@[simp]
theorem ind_of {motive of} (a : SignExpansion) : @Simplicity.ind motive of (.of a) = of a :=
  rfl

/-! ## Order instances -/

instance : Preorder Simplicity where
  le x y := y.val ↾ x.val.length = x.val
  le_refl x := by simp
  le_trans x y z := by grind

theorem le_def {x y : Simplicity} : x ≤ y ↔ y.val ↾ x.val.length = x.val := .rfl
theorem of_le_of {x y} : of x ≤ of y ↔ y ↾ x.length = x := .rfl

theorem le_trunc_of_le_of_length_le {x y : Simplicity} {o : WithTop NatOrdinal}
    (h : x ≤ y) (h' : x.val.length ≤ o) : x ≤ of (val y ↾ o) := by
  simp_all [le_def]

theorem apply_eq_of_le {x y : Simplicity} {o : NatOrdinal} (h : x ≤ y) (hx : x o ≠ 0) :
    x o = y o := by
  rw [← val_apply, ← le_def.1 h, trunc_apply_of_coe_lt, val_apply]
  rwa [← apply_ne_zero]

theorem le_iff_forall {x y : Simplicity} : x ≤ y ↔ ∀ o, x o ≠ 0 → x o = y o := by
  refine ⟨fun h o ↦ apply_eq_of_le h, fun H ↦ ?_⟩
  ext o
  rw [eq_comm]
  obtain ho | ho := lt_or_ge (↑o) x.val.length
  · rw [trunc_apply_of_coe_lt ho]
    exact H _ (apply_ne_zero.2 ho)
  · rwa [trunc_apply_of_le_coe ho, apply_eq_zero]

theorem le_of_le_of_length_le {x y z : Simplicity} (hx : x ≤ z) (hy : y ≤ z)
    (h : x.val.length ≤ y.val.length) : x ≤ y := by
  rw [le_iff_forall]
  intro o ho
  rw [apply_eq_of_le hx ho, apply_eq_of_le hy]
  rw [← val_apply, apply_ne_zero] at ho ⊢
  exact ho.trans_le h

theorem le_or_ge_of_le {x y z : Simplicity} (hx : x ≤ z) (hy : y ≤ z) : x ≤ y ∨ y ≤ x := by
  obtain h | h := le_total x.val.length y.val.length
  · exact .inl <| le_of_le_of_length_le hx hy h
  · exact .inr <| le_of_le_of_length_le hy hx h

theorem of_trunc_le_of (x : SignExpansion) (o : WithTop NatOrdinal) : of (x ↾ o) ≤ of x := by
  rw [of_le_of, length_trunc, ← trunc_trunc_eq, trunc_of_length_le le_rfl]

theorem of_trunc_monotone {x : SignExpansion} : Monotone fun a ↦ of (x ↾ a) := by
  intro a b hab
  dsimp
  rw [← min_eq_right hab, ← trunc_trunc_eq]
  exact of_trunc_le_of _ _

private theorem eq_or_length_lt_of_le {x y : Simplicity} (h : x ≤ y) :
    x = y ∨ x.val.length < y.val.length := by
  rw [le_def] at h
  have := lt_or_ge x.val.length y.val.length
  aesop

theorem eq_of_le_of_length_ge {x y : Simplicity} (h : x ≤ y) (hyx : y.val.length ≤ x.val.length) :
    x = y := by
  obtain rfl | hxy := eq_or_length_lt_of_le h
  · rfl
  · cases hyx.not_gt hxy

theorem eq_of_ge_of_length_le {x y : Simplicity} (h : y ≤ x) (hyx : x.val.length ≤ y.val.length) :
    x = y :=
  (eq_of_le_of_length_ge h hyx).symm

instance : PartialOrder Simplicity where
  le_antisymm x y h₁ h₂ := by
    have := eq_or_length_lt_of_le h₁
    have := eq_or_length_lt_of_le h₂
    grind

instance : OrderBot Simplicity where
  bot_le := by simp [le_def]

instance : NoTopOrder Simplicity where
  exists_not_le s := by
    obtain rfl | hs := eq_or_ne s (.of ⊤)
    · use .of ⊥
      simp [of_le_of]
    · use .of ⊤
      contrapose hs
      apply eq_of_ge_of_length_le hs
      simp

theorem length_strictMono : StrictMono fun x : Simplicity ↦ x.val.length :=
  fun _ _ h ↦ (eq_or_length_lt_of_le h.le).resolve_left h.ne

theorem length_monotone : Monotone fun x : Simplicity ↦ x.val.length :=
  length_strictMono.monotone

theorem _root_.SignExpansion.Small.of_simplicity_le {x y : SignExpansion} [y.Small]
    (h : of x ≤ of y) : x.Small :=
  Small.of_length_le (y := y) (length_monotone h)

/-- Negation is strict *monotone*, not strict antitone! -/
theorem of_neg_val_strictMono : StrictMono fun x : Simplicity ↦ of (-x.val) := by
  intro x y h
  rw [lt_iff_le_and_ne, le_def] at h ⊢
  constructor
  · dsimp
    rw [trunc_neg, length_neg, h.1]
  · simpa using h.2

@[simp]
theorem of_neg_le_of_neg_iff {x y : SignExpansion} : of (-x) ≤ of (-y) ↔ of x ≤ of y := by
  rw [← val_of x, ← val_of y]
  constructor <;> intro h <;> simpa using of_neg_val_strictMono.monotone h

@[simp]
theorem of_neg_lt_of_neg_iff {x y : SignExpansion} : of (-x) < of (-y) ↔ of x < of y := by
  simp [lt_iff_le_and_ne]

theorem of_neg_le_iff {x y : SignExpansion} : of (-x) ≤ of y ↔ of x ≤ of (-y) := by
  rw [← of_neg_le_of_neg_iff, neg_neg]

theorem of_neg_lt_iff {x y : SignExpansion} : of (-x) < of y ↔ of x < of (-y) := by
  rw [← of_neg_lt_of_neg_iff, neg_neg]

@[simp]
theorem of_one_le_iff {x : Simplicity} : of 1 ≤ x ↔ x.val 0 = 1 := by
  simp [le_def]

@[simp]
theorem of_neg_one_le_iff {x : Simplicity} : of (-1) ≤ x ↔ x.val 0 = -1 := by
  simp [le_def]

/-! ## Infimum -/

open Classical in
@[no_expose]
instance : InfSet Simplicity where
  sInf s := if hs : s.Nonempty then
    of (hs.choose.val ↾ sInf ((↑) '' {i | ¬ Function.IsConstOn (fun x ↦ x i) s}))
  else ⊥

@[simp]
protected theorem sInf_empty : sInf ∅ = (⊥ : Simplicity) :=
  dite_eq_right (by simp)

private theorem sInf_eq_of_mem {s : Set Simplicity} {x : Simplicity} (hx : x ∈ s) :
    sInf s = of (x.val ↾ sInf ((↑) '' {i | ¬ Function.IsConstOn (fun x ↦ x i) s})) := by
  have hs : s.Nonempty := ⟨x, hx⟩
  have hsc := hs.choose_spec
  apply (dite_eq_left hs).trans
  rw [of.apply_eq_iff_eq]
  ext i
  obtain ha | ha := lt_or_ge (i : WithTop NatOrdinal)
    (sInf ((↑) '' {i | ¬ Function.IsConstOn (fun x ↦ x i) s}))
  · rw [trunc_apply_of_coe_lt ha, trunc_apply_of_coe_lt ha]
    have := notMem_of_lt_csInf' ha
    simp_rw [Function.not_isConstOn_iff_exists_apply_ne] at this
    grind
  · rw [trunc_apply_of_le_coe ha, trunc_apply_of_le_coe ha]

theorem length_sInf_le {s : Set Simplicity} {o : NatOrdinal}
    (ho : ¬ Function.IsConstOn (fun x ↦ x o) s) : (sInf s).val.length ≤ o := by
  obtain ⟨x, hx, -⟩ := Function.not_isConstOn_iff_exists_apply_ne.1 ho
  rw [sInf_eq_of_mem hx, val_of, length_trunc, min_le_iff]
  exact .inr <| sInf_le ⟨o, ⟨ho, rfl⟩⟩

theorem isConstOn_of_lt_length_sInf {s : Set Simplicity} {o : NatOrdinal}
    (ho : o < (sInf s).val.length) : Function.IsConstOn (fun x ↦ x o) s := by
  contrapose! ho
  exact length_sInf_le ho

theorem isGLB_sInf_of_nonempty {s : Set Simplicity} (hs : s.Nonempty) : IsGLB s (sInf s) := by
  constructor <;> intro x hx
  · rw [sInf_eq_of_mem hx]
    exact of_trunc_le_of ..
  · obtain ⟨y, hy⟩ := hs
    rw [sInf_eq_of_mem hy]
    apply le_trunc_of_le_of_length_le (hx hy)
    rw [le_sInf_iff]
    rintro i ⟨o, H, rfl⟩
    dsimp [Function.IsConstOn] at H
    contrapose! H
    intro a ha b hb
    rw [← apply_ne_zero] at H
    rw [← apply_eq_of_le (hx ha) H, ← apply_eq_of_le (hx hb) H]

theorem sInf_le {s : Set Simplicity} {x : Simplicity} (hx : x ∈ s) : sInf s ≤ x :=
  (isGLB_sInf_of_nonempty ⟨x, hx⟩).1 hx

instance : OrderInfSet Simplicity where
  isGLB_sInf_of_isGLB s x hx := by
    obtain rfl | hs := s.eq_empty_or_nonempty
    · simp at hx
    · exact isGLB_sInf_of_nonempty hs

theorem length_sInf_eq_top_iff {s : Set Simplicity} :
    (sInf s).val.length = ⊤ ↔ ∃ x : Simplicity, x.val.length = ⊤ ∧ s = {x} := by
  constructor
  · intro hs
    obtain (rfl | ⟨x, hx⟩) := s.eq_empty_or_nonempty
    · simp at hs
    · refine ⟨x, ?_, Set.Subsingleton.eq_singleton_of_mem ?_ hx⟩
      · rw [← top_le_iff, ← hs]
        exact length_monotone (sInf_le hx)
      · intro a ha b hb
        have has := sInf_le ha
        have hbs := sInf_le hb
        rw [le_def, hs, trunc_top_right] at has hbs
        rw [← val.injective.eq_iff, has, hbs]
  · rintro ⟨x, hx, rfl⟩
    simpa

theorem small_sInf_of_nontrivial {s : Set Simplicity} (hs : s.Nontrivial) :
    (sInf s).val.Small := by
  contrapose! hs
  rw [small_iff_length_ne_top, not_ne_iff, length_sInf_eq_top_iff] at hs
  obtain ⟨x, -, rfl⟩ := hs
  exact Set.subsingleton_singleton

theorem not_isConstOn_apply_sInf {s : Set Simplicity} (hs : s.Nontrivial) :
    haveI := small_sInf_of_nontrivial hs
    ¬ Function.IsConstOn (fun x ↦ x (Small.length (sInf s).val)) s := by
  have ⟨i, hi, hi'⟩ := csInf_mem (α := WithTop NatOrdinal)
    (s := (↑) '' {i | ¬ Function.IsConstOn (fun x : Simplicity ↦ x i) s}) ?_
  · dsimp at hi
    obtain ⟨x, hx, hx'⟩ := Function.exists_apply_ne_of_not_isConstOn hi 0
    rw [← val_apply, apply_ne_zero] at hx'
    convert hi
    apply Small.length_eq
    rw [sInf_eq_of_mem hx]
    simpa [hi'] using hx'.le
  · rw [Set.image_nonempty]
    contrapose! hs
    simp_rw [Set.ext_iff, Set.mem_ofPred, Set.notMem_empty, iff_false, not_not] at hs
    intro x hx y hy
    ext i
    exact hs i hx hy

instance : SemilatticeInf Simplicity :=
  .ofIsGLB _ fun a b ↦ isGLB_sInf_of_nonempty (by simp)

theorem sInf_pair (x y : Simplicity) : sInf {x, y} = x ⊓ y := (rfl)

theorem length_inf_le {x y : Simplicity} {o : NatOrdinal} (ho : x o ≠ y o) :
    (x ⊓ y).val.length ≤ o :=
  length_sInf_le (by simpa)

theorem apply_eq_of_lt_length_inf {x y : Simplicity} {o : NatOrdinal} (h : o < (x ⊓ y).val.length) :
    x o = y o := by
  apply isConstOn_of_lt_length_sInf h <;> simp

theorem small_inf_of_ne {x y : Simplicity} (h : x ≠ y) : (x ⊓ y).val.Small :=
  small_sInf_of_nontrivial (Set.nontrivial_pair h)

theorem apply_inf_ne {x y : Simplicity} (h : x ≠ y) :
    haveI := small_inf_of_ne h
    x (Small.length (x ⊓ y).val) ≠ y (Small.length (x ⊓ y).val) := by
  simpa [sInf_pair] using not_isConstOn_apply_sInf (Set.nontrivial_pair h)

theorem eq_of_length_inf_eq_top {x y : Simplicity} (h : (x ⊓ y).val.length = ⊤) : x = y := by
  rw [← sInf_pair, length_sInf_eq_top_iff] at h
  obtain ⟨a, _, ha⟩ := h
  obtain ⟨rfl, rfl⟩ : x = a ∧ y = a := by simpa using ha.le
  rfl

theorem _root_.SignExpansion.cmp_apply_length_inf {x y : SignExpansion}
    (h : (of x ⊓ of y).val.Small) :
    cmp (x (Small.length (of x ⊓ of y).val)) (y (Small.length (of x ⊓ of y).val)) = cmp x y := by
  obtain rfl | hxy := eq_or_ne x y
  · simp
  · apply Pi.cmp_toLex_of_minimal
    constructor
    · exact apply_inf_ne hxy
    · intro o ho ho'
      contrapose! ho
      rw [WithTop.lt_untop_iff] at ho
      exact apply_eq_of_lt_length_inf ho

theorem _root_.SignExpansion.lt_iff_apply_inf {x y : SignExpansion} (h : (of x ⊓ of y).val.Small) :
    x < y ↔ x (Small.length (of x ⊓ of y).val) < y (Small.length (of x ⊓ of y).val) := by
  rw [lt_iff_lt_of_cmp_eq_cmp (SignExpansion.cmp_apply_length_inf h)]

theorem _root_.SignExpansion.inf_mem_Icc_of_le {x y : SignExpansion} (h : x ≤ y) :
    (of x ⊓ of y).val ∈ Set.Icc x y := by
  obtain rfl | h := h.eq_or_lt
  · simp
  cases ho : (of x ⊓ of y).val.length with
  | top => simpa [eq_of_length_inf_eq_top ho]
  | coe o =>
    have := Small.of_length_le_coe ho.le
    constructor
    · rw [← le_iff_le_of_cmp_eq_cmp (SignExpansion.cmp_apply_length_inf (by simpa))]
      rw [← lt_iff_lt_of_cmp_eq_cmp (SignExpansion.cmp_apply_length_inf this)] at h
      simpa [SignType.lt_one_iff] using h.lt_top
    · rw [← le_iff_le_of_cmp_eq_cmp (SignExpansion.cmp_apply_length_inf (by simpa))]
      rw [← lt_iff_lt_of_cmp_eq_cmp (SignExpansion.cmp_apply_length_inf this)] at h
      simpa [SignType.neg_one_lt_iff] using h.bot_lt

instance instCompleteSemilatticeInfWithTop : CompleteSemilatticeInf (WithTop Simplicity) where
  isGLB_sInf s := by
    refine WithTop.isGLB_sInf_of_preimage (fun hs ↦ isGLB_sInf_of_nonempty ?_)
      (OrderBot.bddBelow _)
    rwa [WithTop.nonempty_preimage_some_iff]

/-! ## Supremum -/

open Classical in
@[no_expose]
instance : SupSet Simplicity where
  sSup s := if IsChain (· ≤ ·) s then
    of ⟨fun i ↦ if h : ∃ x ∈ s, x i ≠ 0 then h.choose i else 0, ?_⟩ else ⊥
where finally
  intro a b h
  simp only [Set.mem_preimage, Set.mem_singleton_iff, dite_eq_right_iff,
    forall_exists_index, forall_and_index]
  refine fun H x hx hb ↦ isUpperSet_preimage_singleton_zero _ h ?_
  have := H x hx ?_
  · generalize_proofs H' at this
    cases H'.choose_spec.2 this
  · contrapose hb
    exact isUpperSet_preimage_singleton_zero _ h hb

private theorem sSup_apply_of_mem {x : Simplicity} {s : Set Simplicity}
    (hs : IsChain (· ≤ ·) s) (hx : x ∈ s) {o : NatOrdinal} (ho : x o ≠ 0) : sSup s o = x o := by
  dsimp [sSup]
  generalize_proofs
  rw [ite_eq_left hs, of_apply, coe_mk, dite_eq_left ⟨x, hx, ho⟩]
  generalize_proofs H
  obtain ⟨hc, hc'⟩ := H.choose_spec
  obtain h | h := hs.total hx hc <;> rwa [apply_eq_of_le h]

private theorem exists_of_sSup_apply_ne_zero {s : Set Simplicity} (hs : IsChain (· ≤ ·) s)
    {o : NatOrdinal} (ho : sSup s o ≠ 0) : ∃ x ∈ s, x o ≠ 0 := by
  dsimp [sSup] at ho
  #adaptation_note /-- The three lines below are needed since v4.33.0-rc1. -/
  generalize_proofs at ho
  split_ifs at ho
  dsimp at ho
  aesop

private theorem isLUB_sSup_of_isChain {s : Set Simplicity} (hs : IsChain (· ≤ ·) s) :
    IsLUB s (sSup s) := by
  constructor <;> intro x hx <;> rw [le_iff_forall] <;> intro o ho
  · exact (sSup_apply_of_mem hs hx ho).symm
  · obtain ⟨y, hy, hy'⟩ := exists_of_sSup_apply_ne_zero hs ho
    rw [sSup_apply_of_mem hs hy hy', apply_eq_of_le (hx hy) hy']

theorem isChain_iff_bddAbove {s : Set Simplicity} : IsChain (· ≤ ·) s ↔ BddAbove s where
  mp hs := ⟨_, (isLUB_sSup_of_isChain hs).1⟩
  mpr hs := by
    obtain ⟨z, hz⟩ := hs
    exact fun x hx y hy _ ↦ le_or_ge_of_le (hz hx) (hz hy)

theorem isLUB_sSup_iff_bddAbove {s : Set Simplicity} : IsLUB s (sSup s) ↔ BddAbove s where
  mp hs := hs.bddAbove
  mpr hs := by
    rw [← isChain_iff_bddAbove] at hs
    exact isLUB_sSup_of_isChain hs

alias ⟨_, isLUB_sSup_of_bddAbove⟩ := isLUB_sSup_iff_bddAbove

theorem sSup_of_not_bddAbove {s : Set Simplicity} (hs : ¬ BddAbove s) : sSup s = ⊥ := by
  apply dite_eq_right
  rwa [isChain_iff_bddAbove]

instance : OrderSupSet Simplicity where
  isLUB_sSup_of_isLUB s x hx := by
    rw [isLUB_sSup_iff_bddAbove]
    exact hx.bddAbove

instance : Max Simplicity where
  max x y := sSup {x, y}

theorem sSup_pair (x y : Simplicity) : sSup {x, y} = x ⊔ y := rfl

protected theorem sup_comm (x y : Simplicity) : x ⊔ y = y ⊔ x :=
  congrArg sSup <| Set.pair_comm x y

protected theorem sup_of_le_right {x y : Simplicity} (h : x ≤ y) : x ⊔ y = y := by
  apply (isLUB_sSup_of_bddAbove ?_).unique
  · simpa [IsLUB, IsLeast, lowerBounds]
  · rw [← isChain_iff_bddAbove]
    exact .pair h

protected theorem sup_of_le_left {x y : Simplicity} (h : y ≤ x) : x ⊔ y = x := by
  rw [Simplicity.sup_comm]
  exact Simplicity.sup_of_le_right h

theorem directedOn_iff_bddAbove {s : Set Simplicity} : DirectedOn (· ≤ ·) s ↔ BddAbove s := by
  rw [← isChain_iff_bddAbove]
  constructor
  · intro hs a ha b hb _
    obtain ⟨c, hc, hc₁, hc₂⟩ := hs a ha b hb
    exact le_or_ge_of_le hc₁ hc₂
  · intro hs a ha b hb
    use a ⊔ b
    obtain h | h := hs.total ha hb
    · rw [Simplicity.sup_of_le_right h]
      exact ⟨hb, h, le_rfl⟩
    · rw [Simplicity.sup_of_le_left h]
      exact ⟨ha, le_rfl, h⟩

instance : CompletePartialOrder Simplicity where
  lubOfDirected _ hs := isLUB_sSup_of_bddAbove (directedOn_iff_bddAbove.1 hs)

open Classical in
instance instCompleteSemilatticeSupWithTop : CompleteSemilatticeSup (WithTop Simplicity) where
  isLUB_sSup _ := WithTop.isLUB_sSup_of_preimage fun _ ↦ isLUB_sSup_of_bddAbove

instance : CompleteLattice (WithTop Simplicity) where
  __ := WithTop.instBoundedOrder
  __ := instCompleteSemilatticeInfWithTop
  __ := completeLatticeOfCompleteSemilatticeSup _

end Simplicity

/-! ## Ordinals -/

namespace NatOrdinal
variable {a b : NatOrdinal}

theorem of_toSignExpansion_strictMono : StrictMono fun o : NatOrdinal ↦ Simplicity.of o := by
  refine fun a b h ↦ lt_of_le_of_ne ?_ ?_
  · rw [Simplicity.le_iff_forall]
    aesop (add unsafe apply [lt_trans])
  · apply_fun fun x ↦ x.val.length
    simpa using h.ne

@[simp]
theorem of_toSignExpansion_le_iff : Simplicity.of a ≤ Simplicity.of b ↔ a ≤ b :=
  of_toSignExpansion_strictMono.le_iff_le

@[simp]
theorem of_toSignExpansion_lt_iff : Simplicity.of a < Simplicity.of b ↔ a < b :=
  of_toSignExpansion_strictMono.lt_iff_lt

end NatOrdinal

namespace SignExpansion
variable {m n : ℕ}

@[simp]
theorem of_natCast_le_iff : Simplicity.of m ≤ Simplicity.of n ↔ m ≤ n := by
  simpa using NatOrdinal.of_toSignExpansion_le_iff (a := m) (b := n)

@[simp]
theorem of_natCast_lt_iff : Simplicity.of m < Simplicity.of n ↔ m < n := by
  simpa using NatOrdinal.of_toSignExpansion_lt_iff (a := m) (b := n)

end SignExpansion

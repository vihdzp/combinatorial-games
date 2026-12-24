/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Surreal.HahnSeries.Basic

/-!
# Surreal Hahn series from ordinal-indexed sequences

In {module}`CombinatorialGames.Surreal.HahnSeries.Basic` we defined {name}`Surreal.HahnSeries.exp`,
which gives a (reverse) order isomorphism between {given -show}`x : Surreal.HahnSeries`
{lean}`Set.Iio x.length` and {lean}`x.support` for a surreal Hahn series {name}`x`. This leads to a
description of {name}`Surreal.HahnSeries` as ordinal-indexed sequences of exponents and
coefficients. It happens to be convenient to define a standalone type for such kinds of sequences.

{given -show}`length : Ordinal`
This file defines
{name (scope := "CombinatorialGames.Surreal.HahnSeries.TermSeq")}`Surreal.TermSeq` as a structure
consisting of a strictly antitone sequence of exponents {lean}`Set.Iio length → Surreal` and
a sequence of non-zero coefficients {lean}`Set.Iio length → ℝ`, for some length
{lean}`length : Ordinal`. We construct an explicit equivalence with {name}`Surreal.HahnSeries` as
{name (scope := "CombinatorialGames.Surreal.HahnSeries.TermSeq")}`Surreal.termSeqHahnSeriesEquiv`.
We use this to prove a recursion principle for surreal Hahn series, and to give easy proofs of more
basic results on them.
-/

universe u

public noncomputable section

namespace Surreal
open Set

/-! ## Term sequences -/

/--
An auxiliary structure for a decreasing sequence of exponents and their bundled coefficients. Use
the coercion {name (scope := "CombinatorialGames.Surreal.HahnSeries.Basic")}`TermSeq.toHahnSeries`
to cast this into a {name}`Surreal.HahnSeries`.
-/
structure TermSeq : Type (u + 1) where
  /-- The length of the sequence. -/
  protected length : Ordinal.{u}
  /-- The exponents in the sequence. -/
  protected exp : Iio length → Surreal.{u}
  /-- The coefficients in the sequence. -/
  protected coeff : Iio length → ℝ
  /-- The sequence of exponents must be strictly antitone. -/
  exp_strictAnti : StrictAnti exp
  /-- All of the coefficients must be non-zero. -/
  coeff_ne_zero (i) : coeff i ≠ 0

attribute [simp, grind .] TermSeq.coeff_ne_zero

namespace TermSeq
open HahnSeries

@[ext]
theorem ext
    {s t : TermSeq} (hl : s.length = t.length)
    (he : ∀ i (hs : i < s.length) (ht : i < t.length), s.exp ⟨i, hs⟩ = t.exp ⟨i, ht⟩)
    (hc : ∀ i (hs : i < s.length) (ht : i < t.length), s.coeff ⟨i, hs⟩ = t.coeff ⟨i, ht⟩)
    : s = t := by
  cases s
  cases t
  cases hl
  simp_rw [mk.injEq, heq_eq_eq, true_and]
  constructor <;> ext x
  · exact he _ x.prop _
  · exact hc _ x.prop _

@[simp, grind =]
theorem exp_lt_exp_iff {s : TermSeq} {i j} : s.exp i < s.exp j ↔ j < i := s.exp_strictAnti.lt_iff_gt

@[simp, grind =]
theorem exp_le_exp_iff {s : TermSeq} {i j} : s.exp i ≤ s.exp j ↔ j ≤ i := s.exp_strictAnti.le_iff_ge

@[simp, grind =]
theorem exp_inj {s : TermSeq} {i j} : s.exp i = s.exp j ↔ i = j := s.exp_strictAnti.injective.eq_iff

@[simps]
instance : Zero TermSeq where
  zero := .mk 0 0 0 (fun _ ↦ by simp) (by simp)

@[simp, grind =]
theorem length_eq_zero {s : TermSeq} : s.length = 0 ↔ s = 0 where
  mp h := by
    ext x _ hx
    · rw [h, zero_length]
    · simp at hx
    · simp at hx
  mpr := by simp +contextual

/-! ### `single` -/

/-- A {name}`TermSeq` with a single term. -/
def single (r : ℝ) (e : Surreal) (hr : r ≠ 0) : TermSeq where
  length := 1
  exp _ := e
  coeff _ := r
  exp_strictAnti _ := by simp
  coeff_ne_zero _ := hr

@[simp, grind =]
theorem length_single (r e hr) : (single r e hr).length = 1 := (rfl)

@[simp, grind =]
theorem exp_single (r e hr) (i : Iio (single r e hr).length) : (single r e hr).exp i = e := (rfl)

@[simp, grind =]
theorem coeff_single (r e hr) (i : Iio (single r e hr).length) : (single r e hr).coeff i = r :=
  (rfl)

attribute [grind =] Order.lt_add_one_iff

/-- Appends a single term at the end of a {name}`TermSeq`. -/
def appendSingle (s : TermSeq) (r : ℝ) (e : Surreal) (hr : r ≠ 0) (he : ∀ i, e < s.exp i)
    : TermSeq where
  length := s.length + 1
  exp i := if h : i = s.length then e else s.exp ⟨i, by grind⟩
  coeff i := if h : i = s.length then r else s.coeff ⟨i, by grind⟩
  exp_strictAnti := by grind [StrictAnti]
  coeff_ne_zero := by grind

@[simp, grind =]
theorem length_appendSingle (s : TermSeq) (r e hr he)
    : (s.appendSingle r e hr he).length = s.length + 1 :=
  (rfl)

@[grind =]
theorem exp_appendSingle (s : TermSeq) (r e hr he) (i : Iio (s.appendSingle r e hr he).length)
    : (s.appendSingle r e hr he).exp i = if h : i = s.length then e else s.exp ⟨i, by grind⟩ := by
  rfl

@[grind =]
theorem coeff_appendSingle (s : TermSeq) (r e hr he) (i : Iio (s.appendSingle r e hr he).length)
    : (s.appendSingle r e hr he).coeff i
      = if h : i = s.length then r else s.coeff ⟨i, by grind⟩ := by
  rfl

theorem exp_eq_exp_appendSingle (s : TermSeq) (r e hr he i)
    : s.exp i = (s.appendSingle r e hr he).exp ⟨i.val, by grind⟩ := by
  unfold appendSingle
  grind

theorem coeff_eq_coeff_appendSingle (s : TermSeq) (r e hr he i)
    : s.coeff i = (s.appendSingle r e hr he).coeff ⟨i.val, by grind⟩ := by
  unfold appendSingle
  grind

@[simp]
theorem exp_appendSingle_same (s : TermSeq) (r e hr he)
    : (s.appendSingle r e hr he).exp ⟨s.length, by grind⟩ = e := by
  unfold appendSingle
  simp

@[simp]
theorem coeff_appendSingle_same (s : TermSeq) (r e hr he)
    : (s.appendSingle r e hr he).coeff ⟨s.length, by grind⟩ = r := by
  unfold appendSingle
  simp

/-! ### `trunc` -/

/-- Truncate a `TermSeq` at the i-th term. -/
def trunc (s : TermSeq) (i : Ordinal) : TermSeq where
  length := min i s.length
  exp j := s.exp ⟨j, by grind⟩
  coeff j := s.coeff ⟨j, by grind⟩
  exp_strictAnti _ := by grind
  coeff_ne_zero := by grind

@[simp, grind =]
theorem length_trunc (s : TermSeq) (i : Ordinal) : (s.trunc i).length = min i s.length := (rfl)

@[simp, grind =]
theorem exp_trunc (s : TermSeq) (i : Ordinal) (j) : (s.trunc i).exp j = s.exp ⟨j.val, by grind⟩ :=
  (rfl)

@[simp, grind =]
theorem coeff_trunc (s : TermSeq) (i : Ordinal) (j)
    : (s.trunc i).coeff j = s.coeff ⟨j.val, by grind⟩ :=
  (rfl)

theorem exp_eq_exp_trunc (s : TermSeq) {i : Ordinal} {j} (hj : j.val < i)
    : s.exp j = (s.trunc i).exp ⟨j, by simpa using ⟨hj, j.prop⟩⟩ :=
  (rfl)

theorem coeff_eq_coeff_trunc (s : TermSeq) (i : Ordinal) (j) (hj : j.val < i)
    : s.coeff j = (s.trunc i).coeff ⟨j, by simpa using ⟨hj, j.prop⟩⟩ :=
  (rfl)

@[simp]
theorem trunc_of_ge {s : TermSeq} {i : Ordinal} (h : s.length ≤ i) : s.trunc i = s := by
  ext
  · simpa
  · rfl
  · rfl

@[simp]
theorem trunc_trunc (s : TermSeq) (i j : Ordinal) : (s.trunc i).trunc j = s.trunc (min i j) := by
  ext
  · simp
    ac_rfl
  · simp
  · simp

theorem trunc_appendSingle {s : TermSeq} {r e hr he} {i} (hi : i ≤ s.length)
    : trunc (s.appendSingle r e hr he) i = trunc s i := by
  ext
  · rw [← Order.lt_add_one_iff] at hi
    rw [length_trunc, length_trunc, length_appendSingle]
    grind
  · simp [exp_appendSingle]; grind
  · simp [coeff_appendSingle]; grind

@[simp]
theorem trunc_appendSingle_self (s : TermSeq) {r e} (hr he)
    : trunc (s.appendSingle r e hr he) s.length = s := by
  rw [trunc_appendSingle le_rfl, trunc_of_ge le_rfl]

theorem trunc_add_one {s : TermSeq} {i} (hi : i < s.length)
    : s.trunc (i + 1)
      = (s.trunc i).appendSingle (s.coeff ⟨i, hi⟩) (s.exp ⟨i, hi⟩) (by simp) (by grind) := by
  ext
  · rw [← Order.add_one_le_iff] at hi
    grind
  · simp [exp_appendSingle]; grind
  · simp [coeff_appendSingle]; grind

open Classical in
private theorem toHahnSeries_aux (o : Ordinal.{u}) (f : Iio o → Surreal.{u} × ℝ)
    : Function.support (fun i ↦ if h : ∃ o, (f o).1 = i then (f <| Classical.choose h).2 else 0)
      ⊆ range (Prod.fst ∘ f) := by
  aesop

/-! ## Term sequences to Hahn series -/

/-- Cast a {name}`TermSeq` into a {name}`HahnSeries`. -/
@[coe]
def toHahnSeries (s : TermSeq) : HahnSeries :=
  have H := toHahnSeries_aux s.length fun i ↦ (s.exp i, s.coeff i)
  .mk _ (small_subset H)
    (.subset
      (by
        rw [wellFoundedOn_range]
        convert! wellFounded_lt (α := Iio s.length)
        ext
        exact s.exp_strictAnti.lt_iff_gt)
      H)

instance : Coe TermSeq HahnSeries where
  coe := toHahnSeries

@[simp, grind =]
theorem coeff_toHahnSeries {s : TermSeq} (i : Iio s.length) : coeff s (s.exp i) = s.coeff i := by
  rw [toHahnSeries, HahnSeries.coeff_mk, dite_eq_left ⟨i, rfl⟩]
  generalize_proofs H
  rw [s.exp_strictAnti.injective <| Classical.choose_spec H]

theorem coeff_toHahnSeries_of_notMem {s : TermSeq} {x : Surreal} (h : x ∉ range s.exp)
    : coeff s x = 0 := by
  grind [toHahnSeries]

@[simp, grind =]
theorem support_toHahnSeries (s : TermSeq) : support s = range s.exp := by
  ext i
  by_cases hi : i ∈ range s.exp
  · obtain ⟨i, rfl⟩ := hi
    simp
  · grind [coeff_toHahnSeries_of_notMem hi]

/-- Order isomorphism between {lean}`Iio s.length` and {lean}`range s.exp`. -/
private def relIso' (s : TermSeq) : (· < · : Iio s.length → _) ≃r (· > · : range s.exp → _) := by
  refine .ofSurjective ⟨⟨fun i ↦ ⟨s.exp i, mem_range_self i⟩, ?_⟩, s.exp_lt_exp_iff⟩ fun _ ↦ ?_
  · -- TODO: why is unfold needed?
    unfold Function.Injective
    aesop
  · aesop

/-- Order isomorphism between {lean}`Iio s.length` and {lean}`support s`. -/
private def relIso (s : TermSeq) : (· < · : Iio s.length → _) ≃r (· > · : support s → _) :=
  (relIso' s).trans (RelIso.subrel (· > ·) (by simp))

@[simp, grind =]
theorem length_toHahnSeries (s : TermSeq) : length s = s.length := by
  rw [← Ordinal.lift_inj, ← type_support, ← Ordinal.type_lt_Iio]
  exact (relIso s).ordinalType_congr.symm

@[simp, grind =]
theorem exp_toHahnSeries (s : TermSeq) (i) : exp s i = s.exp ⟨i, by simpa using i.prop⟩ := by
  change _ = (((RelIso.subrel (· < ·) (by simp)).trans <| relIso s) i).val
  congr
  subsingleton

theorem coeffIdx_toHahnSeries_of_lt {s : TermSeq} {i} (h : i < s.length)
    : coeffIdx s i = s.coeff ⟨i, h⟩ := by
  rw [coeffIdx_of_lt (by simpa), exp_toHahnSeries, coeff_toHahnSeries]

theorem coeffIdx_toHahnSeries_of_ge {s : TermSeq} {i} (h : s.length ≤ i) : coeffIdx s i = 0 :=
  coeffIdx_of_ge (by simpa)

@[aesop simp]
theorem coeffIdx_toHahnSeries (s : TermSeq) (i)
    : coeffIdx s i = if h : i < s.length then s.coeff ⟨i, h⟩ else 0 := by
  split_ifs with h
  · exact coeffIdx_toHahnSeries_of_lt h
  · exact coeffIdx_toHahnSeries_of_ge (le_of_not_gt h)

theorem term_toHahnSeries_of_lt {s : TermSeq} {i} (h : i < s.length)
    : term s i = s.coeff ⟨i, h⟩ * ω^ (s.exp ⟨i, h⟩) := by
  rw [term_of_lt (by simpa), coeffIdx_toHahnSeries_of_lt, exp_toHahnSeries]

theorem term_toHahnSeries_of_ge {s : TermSeq} {i} (h : s.length ≤ i) : term s i = 0 :=
  term_of_ge (by simpa)

@[aesop simp]
theorem term_toHahnSeries (s : TermSeq) (i)
    : term s i = if h : i < s.length then s.coeff ⟨i, h⟩ * ω^ (s.exp ⟨i, h⟩) else 0 := by
  split_ifs with h
  · exact term_toHahnSeries_of_lt h
  · exact term_toHahnSeries_of_ge (le_of_not_gt h)

@[simp]
theorem toHahnSeries_appendSingle {s : TermSeq} {r : ℝ} {e : Surreal} (hr he)
    : appendSingle s r e hr he = s + HahnSeries.single e r := by
  ext j
  by_cases hj : j ∈ range s.exp
  · obtain ⟨j, rfl⟩ := hj
    conv_lhs => rw [exp_eq_exp_appendSingle s r e hr he, coeff_toHahnSeries, coeff_appendSingle]
    simp
    grind
  · rw [coeff_add_apply, coeff_toHahnSeries_of_notMem hj, zero_add]
    obtain rfl | he := eq_or_ne e j
    · conv_lhs => right; rw [← exp_appendSingle_same s r e hr he]
      rw [coeff_toHahnSeries]
      simp
    · rw [coeff_single_of_ne he]
      apply coeff_toHahnSeries_of_notMem
      rw [mem_range]
      grind

@[simp]
theorem toHahnSeries_trunc (s : TermSeq) (i : Ordinal) : s.trunc i = truncIdx s i := by
  obtain hi | hi := lt_or_ge i s.length
  · rw [truncIdx_of_lt (by simpa), exp_toHahnSeries]
    ext j
    by_cases hj : j ∈ range s.exp
    · obtain ⟨⟨j, hj⟩, _, rfl⟩ := hj
      obtain hj' | hj' := lt_or_ge j i
      · rw [coeff_trunc_of_lt, exp_eq_exp_trunc s hj', coeff_toHahnSeries]
        · simp
        · simpa
      · rw [coeff_trunc_of_ge, coeff_toHahnSeries_of_notMem]
        · grind
        · simpa
    · rw [coeff_trunc_eq_zero, coeff_toHahnSeries_of_notMem]
      · grind
      · rwa [← support_toHahnSeries, mem_support_iff, not_ne_iff] at hj
  · rw [trunc_of_ge hi, truncIdx_of_ge (by simpa)]

end TermSeq

/-! ## Hahn series to term sequences -/

namespace HahnSeries

/-- Build a {name}`TermSeq` from a {name}`HahnSeries`. -/
def toTermSeq (x : HahnSeries) : TermSeq where
  length := x.length
  exp := (↑) ∘ x.exp
  coeff i := x.coeffIdx i
  exp_strictAnti _ := by simp
  coeff_ne_zero := by simp

@[simp]
theorem length_toTermSeq (x : HahnSeries) : (toTermSeq x).length = x.length := (rfl)

@[simp]
theorem exp_toTermSeq (x : HahnSeries) (i)
    : (toTermSeq x).exp i = x.exp ⟨i.val, length_toTermSeq _ ▸ i.prop⟩ :=
  (rfl)

@[simp]
theorem coeff_toTermSeq (x : HahnSeries) (i) : (toTermSeq x).coeff i = x.coeffIdx i := (rfl)

private theorem coeff_toTermSeq_toHahnSeries {x : HahnSeries} (i : Iio x.length)
    : coeff (toTermSeq x) (x.exp i) = x.coeffIdx i :=
  TermSeq.coeff_toHahnSeries ..

end HahnSeries

/-- `TermSeq` and `HahnSeries` are alternate representations for the same structure. -/
@[simps!, expose]
def termSeqHahnSeriesEquiv : TermSeq ≃ HahnSeries where
  toFun := TermSeq.toHahnSeries
  invFun := HahnSeries.toTermSeq
  left_inv s := by
    ext x _ h
    · simp
    · simp
    · simp [TermSeq.coeffIdx_toHahnSeries_of_lt h]
  right_inv x := by
    ext i
    by_cases h : i ∈ x.support
    · obtain ⟨⟨i, _⟩, hi, rfl⟩ := HahnSeries.eq_exp_of_mem_support h
      rw [HahnSeries.coeff_toTermSeq_toHahnSeries]
      simp
    · have hx : x.coeff i = 0 := by rwa [← HahnSeries.notMem_support_iff]
      rw [TermSeq.coeff_toHahnSeries_of_notMem, hx]
      simpa [HahnSeries.toTermSeq]

@[simp]
theorem HahnSeries.toHahnSeries_toTermSeq (x : HahnSeries) : HahnSeries.toTermSeq x = x :=
  termSeqHahnSeriesEquiv.apply_symm_apply x

@[simp]
theorem TermSeq.toTermSeq_toHahnSeries (x : TermSeq) : HahnSeries.toTermSeq x = x :=
  termSeqHahnSeriesEquiv.symm_apply_apply x

@[simp]
theorem HahnSeries.toTermSeq_inj {x y : HahnSeries}
    : HahnSeries.toTermSeq x = HahnSeries.toTermSeq y ↔ x = y :=
  termSeqHahnSeriesEquiv.symm.apply_eq_iff_eq

@[simp]
theorem TermSeq.toHahnSeries_inj {x y : TermSeq} : (x : HahnSeries) = y ↔ x = y :=
  termSeqHahnSeriesEquiv.apply_eq_iff_eq

/-! ## Recursion principles -/

namespace HahnSeries

/-- Build data for a {name}`HahnSeries` by building it for a {name}`TermSeq`. -/
def termSeqRecOn {motive : HahnSeries → Sort*} (x : HahnSeries) (mk : ∀ s : TermSeq, motive s)
    : motive x :=
  cast (congrArg _ (toHahnSeries_toTermSeq x)) (mk x.toTermSeq)

@[simp]
theorem termSeqRecOn_coe {motive : HahnSeries → Sort*} {mk} (s : TermSeq)
    : termSeqRecOn (motive := motive) s mk = mk s := by
  rw [termSeqRecOn, cast_eq_iff_heq]
  congr
  exact s.toTermSeq_toHahnSeries

theorem length_add_single
    {x : HahnSeries} {i : Surreal} {r : ℝ} (h : ∀ j ∈ x.support, i < j) (hr : r ≠ 0)
    : (x + single i r).length = x.length + 1 := by
  induction x using termSeqRecOn with
  | mk s
  rw [← TermSeq.toHahnSeries_appendSingle hr fun _ ↦ h _ (by simp), TermSeq.length_toHahnSeries]
  simp

theorem length_add_single_le {x : HahnSeries} {i : Surreal} {r : ℝ} (h : ∀ j ∈ x.support, i < j)
    : (x + single i r).length ≤ x.length + 1 := by
  obtain rfl | hr := eq_or_ne r 0
  · simp
  · rw [length_add_single h hr]

@[simp]
theorem length_single (i : Surreal) {r : ℝ} (hr : r ≠ 0) : length (.single i r) = 1 := by
  rw [← zero_add (single i r), length_add_single _ hr] <;> simp

theorem length_single_le (i : Surreal) (r : ℝ) : length (.single i r) ≤ 1 := by
  obtain rfl | hr := eq_or_ne r 0 <;> simp_all

@[simp]
theorem length_one : length 1 = 1 := by simpa using length_single 0 one_ne_zero

open Order

private theorem isLeast_support_succ {x : HahnSeries} {o : Ordinal} (h : x.length = o + 1)
    : (x.exp ⟨o, by simp [h]⟩).val ∈ lowerBounds x.support := by
  refine fun j hj ↦ ?_
  change _ ≤ ↑(⟨j, hj⟩ : x.support)
  rw [← symm_exp_le_symm_exp_iff, x.exp.symm_apply_apply, ← Subtype.coe_le_coe, ← lt_add_one_iff]
  exact h ▸ symm_exp_lt _

/-- Auxiliary construction for `lengthRecOn`. -/
private def lengthRecOnAux
    {motive : HahnSeries → Sort*}
    (o : Ordinal)
    (succ : ∀ y i r, (∀ j ∈ y.support, i < j) → r ≠ 0 → motive y → motive (y + single i r))
    (limit : ∀ y, IsSuccPrelimit y.length → (∀ z, length z < length y → motive z) → motive y)
    : ∀ x, x.length = o → motive x :=
  SuccOrder.prelimitRecOn o
    (by
      refine fun a _ IH x hx ↦
        cast (congrArg _ <| trunc_add_single (isLeast_support_succ hx))
          (succ (x.trunc <| x.exp ⟨a, ?_⟩) _ _ ?_ ?_ (IH _ ?_))
      all_goals aesop)
    (fun a ha IH x hx ↦ limit _ (hx ▸ ha) fun y hy ↦ IH _ (hx ▸ hy) _ rfl)

private theorem lengthRecOnAux_succ
    {motive : HahnSeries → Sort*} {o a : Ordinal} (ha : a = o + 1) {succ limit}
    : lengthRecOnAux (motive := motive) a succ limit
      = fun x _ ↦
        cast (congrArg _ <| trunc_add_single (isLeast_support_succ <| by simp_all))
          (succ (x.trunc <| x.exp ⟨o, _⟩) _ _ (by grind) (by simp_all)
            (lengthRecOnAux o succ limit _ (by grind))) := by
  subst ha; exact SuccOrder.prelimitRecOn_succ ..

private theorem lengthRecOnAux_limit
    {motive : HahnSeries → Sort*} {o : Ordinal} (ho : IsSuccPrelimit o) {succ limit}
    : lengthRecOnAux (motive := motive) o succ limit
      = fun y hy ↦ limit y (by simp_all) fun z _ ↦ lengthRecOnAux _ succ limit z rfl :=
  SuccOrder.prelimitRecOn_of_isSuccPrelimit _ _ ho

/--
Recursion on the length of a Hahn series, separating out the case where it's a succesor ordinal.
This will be used in order to define the map from {name}`Surreal` into {name}`HahnSeries`.
-/
def lengthRecOn
    {motive : HahnSeries → Sort*}
    (x : HahnSeries)
    (succ : ∀ y i r, (∀ j ∈ y.support, i < j) → r ≠ 0 → motive y → motive (y + single i r))
    (limit : ∀ y, IsSuccPrelimit y.length → (∀ z, length z < length y → motive z) → motive y)
    : motive x :=
  lengthRecOnAux _ succ limit _ rfl

theorem lengthRecOn_succ
    {motive : HahnSeries → Sort*} {succ limit} {x : HahnSeries} {i : Surreal} {r : ℝ}
    (hi : ∀ j ∈ x.support, i < j) (hr : r ≠ 0)
    : lengthRecOn (motive := motive) (x + single i r) succ limit
      = succ _ _ _ hi hr (lengthRecOn x succ limit) := by
  rw [lengthRecOn, lengthRecOnAux_succ (o := x.length), cast_eq_iff_heq, lengthRecOn]
  · have H : ∀ {hx}, ↑((x + single i r).exp ⟨x.length, hx⟩) = i := by
      induction x using termSeqRecOn with
      | mk s
      rw [← TermSeq.toHahnSeries_appendSingle hr fun _ ↦ hi _ (by simp)]
      simp
    congr!
    · rw [H, trunc_add, trunc_single_of_ge le_rfl, add_zero, trunc_eq_self hi]
    · exact H
    · rw [H]
      simpa using mt (hi i) (lt_irrefl i)
  · exact length_add_single hi hr

theorem lengthRecOn_limit
    {motive : HahnSeries → Sort*} {x : HahnSeries} (hx : IsSuccPrelimit x.length) {succ limit}
    : lengthRecOn (motive := motive) x succ limit
      = limit x hx fun y _ ↦ lengthRecOn y succ limit := by
  rw [lengthRecOn, lengthRecOnAux_limit hx]
  rfl

/-! ## Extra lemmas on {name}`Surreal.HahnSeries` -/

theorem length_truncIdx_add_single {x : HahnSeries} (i : Iio x.length) {r : ℝ} (hr : r ≠ 0)
    : (x.truncIdx i + single (x.exp i) r).length = i + 1 := by
  rw [length_add_single _ hr, length_truncIdx]
  · grind
  · rw [truncIdx_of_lt i.prop, support_trunc]
    aesop

theorem length_truncIdx_add_single_le {x : HahnSeries} (i : Iio x.length) (r : ℝ)
    : (x.truncIdx i + single (x.exp i) r).length ≤ i + 1 := by
  obtain rfl | hr := eq_or_ne r 0
  · simp
  · rw [length_truncIdx_add_single _ hr]

@[simp]
theorem truncIdx_truncIdx (x : HahnSeries) (i j : Ordinal)
    : (x.truncIdx i).truncIdx j = x.truncIdx (min i j) := by
  induction x using termSeqRecOn with
  | mk s
  simp [← TermSeq.toHahnSeries_trunc]

@[aesop simp]
theorem coeffIdx_truncIdx (x : HahnSeries) (i : Ordinal)
    : (x.truncIdx i).coeffIdx = fun j ↦ if j < i then x.coeffIdx j else 0 := by
  ext j
  induction x using termSeqRecOn with
  | mk s
  rw [← TermSeq.toHahnSeries_trunc, TermSeq.coeffIdx_toHahnSeries]
  aesop

theorem coeffIdx_truncIdx_of_lt {x : HahnSeries} {i j : Ordinal} (h : j < i)
    : (x.truncIdx i).coeffIdx j = x.coeffIdx j := by
  rw [coeffIdx_truncIdx]
  exact ite_eq_left h

theorem coeffIdx_truncIdx_of_ge {x : HahnSeries} {i j : Ordinal} (h : i ≤ j)
    : (x.truncIdx i).coeffIdx j = 0 := by
  rw [coeffIdx_truncIdx]
  exact ite_eq_right h.not_gt

theorem truncIdx_add_one {x : HahnSeries} {i : Ordinal} (hi : i < x.length)
    : x.truncIdx (i + 1) = x.truncIdx i + single (x.exp ⟨i, hi⟩) (x.coeffIdx i) := by
  induction x using termSeqRecOn with
  | mk s
  rw [← TermSeq.toHahnSeries_trunc, ← TermSeq.toHahnSeries_trunc, TermSeq.exp_toHahnSeries,
    ← TermSeq.toHahnSeries_appendSingle, TermSeq.trunc_add_one]
  · congr
    rw [TermSeq.coeffIdx_toHahnSeries_of_lt (by simpa using hi)]
  · simpa using hi
  · simp_rw [TermSeq.exp_trunc]
    grind

theorem eq_of_length_eq_add_one {x : HahnSeries} {i : Ordinal} (hi : x.length = i + 1)
    : x = x.truncIdx i + single (x.exp ⟨i, by simp [hi]⟩) (x.coeffIdx i) :=
  (truncIdx_of_ge hi.le).symm.trans (truncIdx_add_one ..)

theorem support_truncIdx_strictMonoOn {x : HahnSeries}
    : StrictMonoOn (fun i ↦ (truncIdx x i).support) (Iio x.length) := by
  intro i hi j hj h
  dsimp
  rw [← min_eq_right h.le, ← truncIdx_truncIdx]
  apply support_truncIdx_ssubset
  simp_all

theorem support_truncIdx_mono {x : HahnSeries} : Monotone fun i ↦ (truncIdx x i).support := by
  intro i j h
  dsimp
  rw [← min_eq_right h, ← truncIdx_truncIdx]
  exact support_truncIdx_subset ..

@[simp]
theorem exp_truncIdx {x : HahnSeries} {i : Ordinal} (j : Iio (x.truncIdx i).length)
    : (x.truncIdx i).exp j = ⟨x.exp ⟨j, by aesop⟩, by have := j.prop; aesop⟩ := by
  induction x using termSeqRecOn with
  | mk s
  apply Subtype.val_injective
  rw [exp_congr (TermSeq.toHahnSeries_trunc s i).symm]
  simp

theorem term_truncIdx_of_lt {x : HahnSeries} {i j : Ordinal} (h : j < i)
    : (x.truncIdx i).term j = x.term j := by
  obtain h' | h' := le_or_gt x.length j
  · rw [truncIdx_of_ge (h'.trans h.le)]
  · rw [term_of_lt, term_of_lt h', coeffIdx_truncIdx_of_lt h]
    · simp
    · simpa [h]

theorem term_truncIdx_of_ge {x : HahnSeries} {i j : Ordinal} (h : i ≤ j)
    : (x.truncIdx i).term j = 0 := by
  rw [term_of_ge]
  simp [h]

theorem term_injective : term.Injective := by
  intro x y h
  induction x using termSeqRecOn with
  | mk s
  induction y using termSeqRecOn with
  | mk t
  congr
  ext i
  · refine eq_of_forall_ge_iff fun _ ↦ ?_
    simp_rw [← TermSeq.length_toHahnSeries, ← term_eq_zero, h]
  · have := congrFun h i
    convert congrArg Surreal.wlog this
      <;> · rw [wlog_term, TermSeq.exp_toHahnSeries]
            simpa
  · have := congrFun h i
    convert congrArg Surreal.leadingCoeff this
      <;> rw [leadingCoeff_term, TermSeq.coeffIdx_toHahnSeries_of_lt]

@[simp]
theorem term_inj {x y : HahnSeries} : x.term = y.term ↔ x = y := term_injective.eq_iff

end HahnSeries
end Surreal
end

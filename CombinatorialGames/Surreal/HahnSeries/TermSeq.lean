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

/-! ## Assemble Hahn series from sequences -/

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

open Classical in
private theorem toHahnSeries_aux (o : Ordinal.{u}) (f : Iio o → Surreal.{u} × ℝ)
    : Function.support (fun i ↦ if h : ∃ o, (f o).1 = i then (f <| Classical.choose h).2 else 0)
      ⊆ range (Prod.fst ∘ f) := by
  aesop

/-- Cast a sequence of terms into a {name}`HahnSeries`. -/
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

/-- Order isomorphism between {lean}`Iio s.length` and the range of {lean}`s.exp`. -/
private def relIso' (s : TermSeq) : (· < · : Iio s.length → _) ≃r (· > · : range s.exp → _) := by
  refine .ofSurjective ⟨⟨fun i ↦ ⟨s.exp i, mem_range_self i⟩, ?_⟩, s.exp_lt_exp_iff⟩ fun _ ↦ ?_
  · -- TODO: why is unfold needed?
    unfold Function.Injective
    aesop
  · aesop

/-- Order isomorphism between {lean}`Iio s.length` and the support of {name}`s`. -/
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

end TermSeq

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

end Surreal
end

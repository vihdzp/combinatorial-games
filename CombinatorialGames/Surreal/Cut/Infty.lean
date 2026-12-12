/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

<<<<<<< HEAD
public import CombinatorialGames.Game.Canonical
=======
>>>>>>> infty2
public import CombinatorialGames.Surreal.Cut.Birthday
public import CombinatorialGames.Surreal.Real

import CombinatorialGames.Mathlib.WithTop
import CombinatorialGames.Surreal.Birthday.Dyadic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Least infinite cut

We define the cut `∞` as the smallest cut which is larger than all natural numbers, and provide a
basic API.
-/

theorem NatOrdinal.withTop_lt_omega0 {x : WithTop NatOrdinal} :
    x < of .omega0 ↔ ∃ n : ℕ, x = n := by
  cases x with
  | top => simp
  | coe x => simpa using NatOrdinal.lt_omega0

public section

namespace Surreal
namespace Cut

/-! ### Basic results -/

/-- The cut `∞` is the least cut larger than all natural numbers. -/
noncomputable def infty : Cut :=
  ⨆ n : ℕ, leftSurreal n

@[inherit_doc] scoped notation "∞" => infty

@[simp] theorem rightSurreal_natCast_lt_infty (n : ℕ) : rightSurreal n < ∞ := by
  apply lt_of_lt_of_le (b := leftSurreal (n + 1 :))
  · simp
  · exact le_iSup (fun n : ℕ ↦ leftSurreal n) _
theorem leftSurreal_natCast_lt_infty (n : ℕ) : leftSurreal n < ∞ :=
  (leftSurreal_lt_rightSurreal n).trans (rightSurreal_natCast_lt_infty n)
@[simp] theorem natCast_mem_left_infty (n : ℕ) : (n : Surreal) ∈ ∞.left := by
  simpa using leftSurreal_natCast_lt_infty n

@[simp] theorem rightSurreal_realCast_lt_infty (r : ℝ) : rightSurreal r < ∞ := by
  obtain ⟨m, hm⟩ := exists_nat_ge r
  grw [hm, Real.toSurreal_natCast, rightSurreal_natCast_lt_infty]
theorem leftSurreal_realCast_lt_infty (r : ℝ) : leftSurreal r < ∞ :=
  (leftSurreal_lt_rightSurreal r).trans (rightSurreal_realCast_lt_infty r)
@[simp] theorem realCast_mem_left_infty (r : ℝ) : (r : Surreal) ∈ ∞.left := by
  simpa using leftSurreal_realCast_lt_infty r

@[simp] theorem rightSurreal_ratCast_lt_infty (q : ℚ) : rightSurreal q < ∞ := by
  simpa using rightSurreal_realCast_lt_infty q
theorem leftSurreal_ratCast_lt_infty (q : ℚ) : leftSurreal q < ∞ := by
  simpa using realCast_mem_left_infty q
@[simp] theorem ratCast_mem_left_infty (q : ℚ) : (q : Surreal) ∈ ∞.left := by
  simpa using realCast_mem_left_infty q

@[simp] theorem rightSurreal_intCast_lt_infty (n : ℤ) : rightSurreal n < ∞ := by
  simpa using rightSurreal_ratCast_lt_infty n
theorem leftSurreal_intCast_lt_infty (n : ℤ) : leftSurreal n < ∞ := by
  simpa using ratCast_mem_left_infty n
@[simp] theorem intCast_mem_left_infty (n : ℤ) : (n : Surreal) ∈ ∞.left := by
  simpa using ratCast_mem_left_infty n

@[simp] theorem rightSurreal_one_lt_infty : rightSurreal 1 < ∞ := by
  simpa using rightSurreal_natCast_lt_infty 1
theorem leftSurreal_one_lt_infty : leftSurreal 1 < ∞ := by
  simpa using natCast_mem_left_infty 1
@[simp high] theorem one_mem_left_infty : 1 ∈ ∞.left := by
  simpa using natCast_mem_left_infty 1

@[simp] theorem rightSurreal_zero_lt_infty : rightSurreal 0 < ∞ := by
  simpa using rightSurreal_natCast_lt_infty 0
theorem leftSurreal_zero_lt_infty : leftSurreal 0 < ∞ := by
  simpa using natCast_mem_left_infty 0
@[simp] theorem zero_mem_left_infty : 0 ∈ ∞.left := by
  simpa using natCast_mem_left_infty 0

theorem iSup_leftSurreal_natCast : ⨆ n : ℕ, leftSurreal n = ∞ := (rfl)
theorem iSup_rightSurreal_natCast : ⨆ n : ℕ, rightSurreal n = ∞ := by
  refine le_antisymm ?_ (iSup_mono ?_) <;> simp

theorem exists_lt_rightSurreal_of_lt_infty {x : Cut} (hx : x < ∞) :
    ∃ n : ℕ, x < rightSurreal n := by
  rw [infty, lt_iSup_iff] at hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨n + 1, hn.trans (by simp)⟩
theorem exists_lt_leftSurreal_of_lt_infty {x : Cut} (hx : x < ∞) :
    ∃ n : ℕ, x < leftSurreal n := by
  rwa [infty, lt_iSup_iff] at hx

theorem lt_infty_iff_exists_le_leftSurreal_realCast {x : Cut} :
    x < ∞ ↔ ∃ r : ℝ, x ≤ leftSurreal r := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (leftSurreal_realCast_lt_infty n)⟩
  obtain ⟨n, hn⟩ := exists_lt_leftSurreal_of_lt_infty hx
  exact ⟨n, mod_cast hn.le⟩
theorem lt_infty_iff_exists_le_rightSurreal_realCast {x : Cut} :
    x < ∞ ↔ ∃ r : ℝ, x ≤ rightSurreal r := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (rightSurreal_realCast_lt_infty n)⟩
  obtain ⟨n, hn⟩ := exists_lt_rightSurreal_of_lt_infty hx
  exact ⟨n, mod_cast hn.le⟩
theorem lt_infty_iff_exists_lt_leftSurreal_realCast {x : Cut} :
    x < ∞ ↔ ∃ r : ℝ, x < leftSurreal r := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans <| by simp⟩
  obtain ⟨n, hn⟩ := exists_lt_leftSurreal_of_lt_infty hx
  exact ⟨n, mod_cast hn⟩
theorem lt_infty_iff_exists_lt_rightSurreal_realCast {x : Cut} :
    x < ∞ ↔ ∃ r : ℝ, x < rightSurreal r := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans <| by simp⟩
  obtain ⟨n, hn⟩ := exists_lt_rightSurreal_of_lt_infty hx
  exact ⟨n, mod_cast hn⟩

theorem lt_infty_iff_exists_le_leftSurreal_ratCast {x : Cut} :
    x < ∞ ↔ ∃ q : ℚ, x ≤ leftSurreal q := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (leftSurreal_ratCast_lt_infty n)⟩
  obtain ⟨n, hn⟩ := exists_lt_leftSurreal_of_lt_infty hx
  exact ⟨n, mod_cast hn.le⟩
theorem lt_infty_iff_exists_le_rightSurreal_ratCast {x : Cut} :
    x < ∞ ↔ ∃ q : ℚ, x ≤ rightSurreal q := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (rightSurreal_ratCast_lt_infty n)⟩
  obtain ⟨n, hn⟩ := exists_lt_rightSurreal_of_lt_infty hx
  exact ⟨n, mod_cast hn.le⟩
theorem lt_infty_iff_exists_lt_leftSurreal_ratCast {x : Cut} :
    x < ∞ ↔ ∃ q : ℚ, x < leftSurreal q := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans <| by simp⟩
  obtain ⟨n, hn⟩ := exists_lt_leftSurreal_of_lt_infty hx
  exact ⟨n, mod_cast hn⟩
theorem lt_infty_iff_exists_lt_rightSurreal_ratCast {x : Cut} :
    x < ∞ ↔ ∃ q : ℚ, x < rightSurreal q := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans <| by simp⟩
  obtain ⟨n, hn⟩ := exists_lt_rightSurreal_of_lt_infty hx
  exact ⟨n, mod_cast hn⟩

theorem lt_infty_iff_exists_le_leftSurreal_intCast {x : Cut} :
    x < ∞ ↔ ∃ n : ℤ, x ≤ leftSurreal n := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (leftSurreal_intCast_lt_infty n)⟩
  obtain ⟨n, hn⟩ := exists_lt_leftSurreal_of_lt_infty hx
  exact ⟨n, mod_cast hn.le⟩
theorem lt_infty_iff_exists_le_rightSurreal_intCast {x : Cut} :
    x < ∞ ↔ ∃ n : ℤ, x ≤ rightSurreal n := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (rightSurreal_intCast_lt_infty n)⟩
  obtain ⟨n, hn⟩ := exists_lt_rightSurreal_of_lt_infty hx
  exact ⟨n, mod_cast hn.le⟩
theorem lt_infty_iff_exists_lt_leftSurreal_intCast {x : Cut} :
    x < ∞ ↔ ∃ n : ℤ, x < leftSurreal n := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans <| by simp⟩
  obtain ⟨n, hn⟩ := exists_lt_leftSurreal_of_lt_infty hx
  exact ⟨n, mod_cast hn⟩
theorem lt_infty_iff_exists_lt_rightSurreal_intCast {x : Cut} :
    x < ∞ ↔ ∃ n : ℤ, x < rightSurreal n := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans <| by simp⟩
  obtain ⟨n, hn⟩ := exists_lt_rightSurreal_of_lt_infty hx
  exact ⟨n, mod_cast hn⟩

theorem lt_infty_iff_exists_le_leftSurreal_natCast {x : Cut} :
    x < ∞ ↔ ∃ n : ℕ, x ≤ leftSurreal n := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (leftSurreal_natCast_lt_infty n)⟩
  obtain ⟨n, hn⟩ := exists_lt_leftSurreal_of_lt_infty hx
  exact ⟨n, hn.le⟩
theorem lt_infty_iff_exists_le_rightSurreal_natCast {x : Cut} :
    x < ∞ ↔ ∃ n : ℕ, x ≤ rightSurreal n := by
  refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (rightSurreal_natCast_lt_infty n)⟩
  obtain ⟨n, hn⟩ := exists_lt_rightSurreal_of_lt_infty hx
  exact ⟨n, hn.le⟩
theorem lt_infty_iff_exists_lt_leftSurreal_natCast {x : Cut} :
    x < ∞ ↔ ∃ n : ℕ, x < leftSurreal n :=
  ⟨exists_lt_leftSurreal_of_lt_infty, fun ⟨n, hn⟩ ↦ hn.trans <| by simp⟩
theorem lt_infty_iff_exists_lt_rightSurreal_natCast {x : Cut} :
    x < ∞ ↔ ∃ n : ℕ, x < rightSurreal n :=
  ⟨exists_lt_rightSurreal_of_lt_infty, fun ⟨n, hn⟩ ↦ hn.trans <| by simp⟩

private theorem add_realCast_mem_left_infty {a : Surreal} {r : ℝ} (ha : a ∈ ∞.left) :
    a + r ∈ ∞.left := by
  rw [← leftSurreal_lt_iff, lt_infty_iff_exists_le_leftSurreal_realCast] at ha ⊢
  obtain ⟨m, hm⟩ := ha
  refine ⟨m + r, ?_⟩
  simpa using hm

@[simp]
theorem add_realCast_mem_left_infty_iff {a : Surreal} {r : ℝ} :
    a + r ∈ ∞.left ↔ a ∈ ∞.left := by
  refine ⟨fun hx ↦ ?_, add_realCast_mem_left_infty⟩
  simpa using add_realCast_mem_left_infty hx (r := -r)
@[simp]
theorem realCast_add_mem_left_infty_iff {a : Surreal} {r : ℝ} :
    r + a ∈ ∞.left ↔ a ∈ ∞.left := by
  rw [add_comm, add_realCast_mem_left_infty_iff]
@[simp]
theorem sub_realCast_mem_left_infty_iff {a : Surreal} {r : ℝ} :
    a - r ∈ ∞.left ↔ a ∈ ∞.left := by
  simpa [sub_eq_add_neg] using add_realCast_mem_left_infty_iff (r := -r)
@[simp]
theorem add_realCast_mem_right_infty_iff {a : Surreal} {r : ℝ} :
    a + r ∈ ∞.right ↔ a ∈ ∞.right := by
  simp [← notMem_left_iff]
@[simp]
theorem realCast_add_mem_right_infty_iff {a : Surreal} {r : ℝ} :
    r + a ∈ ∞.right ↔ a ∈ ∞.right := by
  simp [← notMem_left_iff]
@[simp]
theorem sub_realCast_mem_right_infty_iff {a : Surreal} {r : ℝ} :
    a - r ∈ ∞.right ↔ a ∈ ∞.right := by
  simp [← notMem_left_iff]

@[simp]
theorem add_ratCast_mem_left_infty_iff {a : Surreal} {q : ℚ} :
    a + q ∈ ∞.left ↔ a ∈ ∞.left := by
  simpa using add_realCast_mem_left_infty_iff (r := q)
@[simp]
theorem ratCast_add_mem_left_infty_iff {a : Surreal} {q : ℚ} :
    q + a ∈ ∞.left ↔ a ∈ ∞.left := by
  simpa using realCast_add_mem_left_infty_iff (r := q)
@[simp]
theorem sub_ratCast_mem_left_infty_iff {a : Surreal} {q : ℚ} :
    a - q ∈ ∞.left ↔ a ∈ ∞.left := by
  simpa using sub_realCast_mem_left_infty_iff (r := q)
@[simp]
theorem add_ratCast_mem_right_infty_iff {a : Surreal} {q : ℚ} :
    a + q ∈ ∞.right ↔ a ∈ ∞.right := by
  simpa using add_realCast_mem_right_infty_iff (r := q)
@[simp]
theorem ratCast_add_mem_right_infty_iff {a : Surreal} {q : ℚ} :
    q + a ∈ ∞.right ↔ a ∈ ∞.right := by
  simpa using realCast_add_mem_right_infty_iff (r := q)
@[simp]
theorem sub_ratCast_mem_right_infty_iff {a : Surreal} {q : ℚ} :
    a - q ∈ ∞.right ↔ a ∈ ∞.right := by
  simpa using sub_realCast_mem_right_infty_iff (r := q)

@[simp]
theorem add_intCast_mem_left_infty_iff {a : Surreal} {n : ℤ} :
    a + n ∈ ∞.left ↔ a ∈ ∞.left := by
  simpa using add_ratCast_mem_left_infty_iff (q := n)
@[simp]
theorem intCast_add_mem_left_infty_iff {a : Surreal} {n : ℤ} :
    n + a ∈ ∞.left ↔ a ∈ ∞.left := by
  simpa using ratCast_add_mem_left_infty_iff (q := n)
@[simp]
theorem sub_intCast_mem_left_infty_iff {a : Surreal} {n : ℤ} :
    a - n ∈ ∞.left ↔ a ∈ ∞.left := by
  simpa using sub_ratCast_mem_left_infty_iff (q := n)
@[simp]
theorem add_intCast_mem_right_infty_iff {a : Surreal} {n : ℤ} :
    a + n ∈ ∞.right ↔ a ∈ ∞.right := by
  simpa using add_ratCast_mem_right_infty_iff (q := n)
@[simp]
theorem intCast_add_mem_right_infty_iff {a : Surreal} {n : ℤ} :
    n + a ∈ ∞.right ↔ a ∈ ∞.right := by
  simpa using ratCast_add_mem_right_infty_iff (q := n)
@[simp]
theorem sub_intCast_mem_right_infty_iff {a : Surreal} {n : ℤ} :
    a - n ∈ ∞.right ↔ a ∈ ∞.right := by
  simpa using sub_ratCast_mem_right_infty_iff (q := n)

@[simp]
theorem add_natCast_mem_left_infty_iff {a : Surreal} {n : ℕ} :
    a + n ∈ ∞.left ↔ a ∈ ∞.left := by
  simpa using add_intCast_mem_left_infty_iff (n := n)
@[simp]
theorem natCast_add_mem_left_infty_iff {a : Surreal} {n : ℕ} :
    n + a ∈ ∞.left ↔ a ∈ ∞.left := by
  simpa using intCast_add_mem_left_infty_iff (n := n)
@[simp]
theorem sub_natCast_mem_left_infty_iff {a : Surreal} {n : ℕ} :
    a - n ∈ ∞.left ↔ a ∈ ∞.left := by
  simpa using sub_intCast_mem_left_infty_iff (n := n)
@[simp]
theorem add_natCast_mem_right_infty_iff {a : Surreal} {n : ℕ} :
    a + n ∈ ∞.right ↔ a ∈ ∞.right := by
  simpa using add_intCast_mem_right_infty_iff (n := n)
@[simp]
theorem natCast_add_mem_right_infty_iff {a : Surreal} {n : ℕ} :
    n + a ∈ ∞.right ↔ a ∈ ∞.right := by
  simpa using intCast_add_mem_right_infty_iff (n := n)
@[simp]
theorem sub_natCast_mem_right_infty_iff {a : Surreal} {n : ℕ} :
    a - n ∈ ∞.right ↔ a ∈ ∞.right := by
  simpa using sub_intCast_mem_right_infty_iff (n := n)

@[simp]
theorem add_one_mem_left_infty_iff {a : Surreal} :
    a + 1 ∈ ∞.left ↔ a ∈ ∞.left := by
  simpa using add_natCast_mem_left_infty_iff (n := 1)
@[simp]
theorem one_add_mem_left_infty_iff {a : Surreal} :
    1 + a ∈ ∞.left ↔ a ∈ ∞.left := by
  simpa using natCast_add_mem_left_infty_iff (n := 1)
@[simp]
theorem sub_one_mem_left_infty_iff {a : Surreal} :
    a - 1 ∈ ∞.left ↔ a ∈ ∞.left := by
  simpa using sub_natCast_mem_left_infty_iff (n := 1)
@[simp]
theorem add_one_mem_right_infty_iff {a : Surreal} :
    a + 1 ∈ ∞.right ↔ a ∈ ∞.right := by
  simpa using add_natCast_mem_right_infty_iff (n := 1)
@[simp]
theorem one_add_mem_right_infty_iff {a : Surreal} :
    1 + a ∈ ∞.right ↔ a ∈ ∞.right := by
  simpa using natCast_add_mem_right_infty_iff (n := 1)
@[simp]
theorem sub_one_mem_right_infty_iff {a : Surreal} :
    a - 1 ∈ ∞.right ↔ a ∈ ∞.right := by
  simpa using sub_natCast_mem_right_infty_iff (n := 1)

@[simp] theorem realCast_vadd_infty (r : ℝ) : (r : Surreal) +ᵥ ∞ = ∞ := by ext; simp
@[simp] theorem ratCast_vadd_infty (q : ℚ) : (q : Surreal) +ᵥ ∞ = ∞ := by ext; simp
@[simp] theorem intCast_vadd_infty (n : ℤ) : (n : Surreal) +ᵥ ∞ = ∞ := by ext; simp
@[simp] theorem natCast_vadd_infty (n : ℕ) : (n : Surreal) +ᵥ ∞ = ∞ := by ext; simp
@[simp] theorem one_vadd_infty : (1 : Surreal) +ᵥ ∞ = ∞ := by ext; simp

theorem not_numeric_infty : ¬∞.Numeric :=
  fun h ↦ by simpa using @Numeric.vadd_eq_self ∞ h 1

theorem infty_lt_leftSurreal_omega0 : ∞ < leftSurreal (NatOrdinal.of .omega0) := by
  refine lt_of_le_of_ne (le_of_forall_lt fun x hx ↦ ?_)
    fun hx ↦ not_numeric_infty <| hx ▸ Numeric.leftSurreal _
  obtain ⟨n, hn⟩ := exists_lt_leftSurreal_of_lt_infty hx
  apply hn.trans
  simp

theorem infty_lt_rightSurreal_omega0 : ∞ < rightSurreal (NatOrdinal.of .omega0) :=
  infty_lt_leftSurreal_omega0.trans (leftSurreal_lt_rightSurreal _)

@[simp]
theorem bot_lt_infty : ⊥ < ∞ := by
  trans leftSurreal 0 <;> simp

@[simp]
theorem infty_lt_top : ∞ < ⊤ :=
  infty_lt_leftSurreal_omega0.trans (leftSurreal_lt_top _)

/-! ### Birthday -/

open Ordinal

theorem mem_left_infty_of_birthday_lt {a : Surreal} (ha : a.birthday < NatOrdinal.of ω) :
    a ∈ ∞.left := by
  obtain ⟨q, rfl⟩ := birthday_lt_omega0_iff.1 ha
  exact ratCast_mem_left_infty _

theorem lt_infty_of_birthday_lt {x : Cut}
    (hx : x.birthday < NatOrdinal.of ω) (hx' : x ≠ ⊤) : x < ∞ := by
  obtain ⟨s, rfl | rfl, hs⟩ := birthday_eq_sSup_birthday x <;> rw [← hs] at hx
  · obtain rfl | ⟨x, hxs⟩ := s.eq_empty_or_nonempty
    · simp at hx'
    · apply (sInf_le (Set.mem_image_of_mem _ hxs)).trans_lt
      rw [leftSurreal_lt_iff]
      apply mem_left_infty_of_birthday_lt
      grw [← Order.add_one_le_iff, ← WithTop.coe_le_coe, ← hx]
      exact le_sSup <| Set.mem_image_of_mem _ hxs
  · obtain ⟨n, hn⟩ := NatOrdinal.withTop_lt_omega0.1 hx
    apply (rightSurreal_natCast_lt_infty n).trans_le'
    simp only [sSup_le_iff, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      OrderEmbedding.le_iff_le]
    intro a ha
    grw [le_toSurreal_birthday a, NatOrdinal.toSurreal_le_natCast, ← WithTop.coe_le_coe,
      Order.le_add_one a.birthday, WithTop.coe_natCast, ← hn]
    exact le_sSup (Set.mem_image_of_mem _ ha)

@[simp]
theorem birthday_infty : ∞.birthday = NatOrdinal.of ω := by
  apply le_antisymm
  · grw [← iSup_rightSurreal_natCast, birthday_iSup_rightSurreal_le]
    simp
  · by_contra! h
    exact (lt_infty_of_birthday_lt h infty_lt_top.ne).false

theorem rightGame_lt_infty_of_leftGame {x : Game} (hx : leftGame x < ∞) :
    rightGame x < ∞ := by
  obtain ⟨n, hn⟩ := lt_infty_iff_exists_le_leftSurreal_intCast.1 hx
  apply (rightSurreal_intCast_lt_infty (n + 1)).trans'
  rw [lt_rightSurreal_iff, right_rightGame, Set.mem_ofPred_eq]
  rw [le_leftSurreal_iff, right_leftGame, Set.mem_ofPred_eq] at hn
  grw [hn]
  simpa using (zero_lt_one' Game).not_ge

theorem neg_infty_lt_leftGame_lt_infty_of_rightGame {x : Game} (hx : -∞ < rightGame x) :
    -∞ < leftGame x := by
  rw [Cut.neg_lt] at hx ⊢
  revert hx
  simpa using rightGame_lt_infty_of_leftGame (x := -x)

end Cut
end Surreal

/-! ### Bounds for games -/

namespace IGame
open Surreal Cut

namespace Short
variable (x : IGame) [x.Short]

theorem leftGame_lt_infty : leftGame (.mk x) < ∞ := by
  obtain ⟨n, hn⟩ := Short.exists_lt_natCast x
  apply (rightSurreal_natCast_lt_infty n).trans'
  simpa [← Game.mk_le_mk] using hn.le

theorem rightGame_lt_infty : rightGame (.mk x) < ∞ :=
  rightGame_lt_infty_of_leftGame (leftGame_lt_infty x)

theorem neg_infty_lt_leftGame : -∞ < leftGame (.mk x) := by
  simpa [Cut.neg_lt] using Short.rightGame_lt_infty (-x)

theorem neg_infty_lt_rightGame : -∞ < rightGame (.mk x) := by
  simpa [Cut.neg_lt] using Short.leftGame_lt_infty (-x)

theorem supLeft_lt_infty : supLeft x < ∞ := by
  obtain hx | ⟨y, hy⟩ := xᴸ.eq_empty_or_nonempty
  · simp [supLeft_of_eq_empty hx]
  · rw [supLeft, (Short.finite_moves _ x).ciSup_lt_iff ⟨y, by simpa⟩]
    intro z hz
    short
    exact rightGame_lt_infty z

variable {x} in
theorem infRight_lt_infty (hx : xᴿ.Nonempty) : infRight x < ∞ := by
  obtain ⟨y, hy⟩ := hx
  short
  exact (infRight_le_of_mem hy).trans_lt (leftGame_lt_infty y)

variable {x} in
theorem neg_infty_lt_supLeft (hx : xᴸ.Nonempty) : -∞ < supLeft x := by
  revert hx
  simpa [Cut.neg_lt] using infRight_lt_infty (x := -x)

theorem neg_infty_lt_infRight : -∞ < infRight x := by
  simpa [Cut.neg_lt] using supLeft_lt_infty (x := -x)

end Short

namespace IsUndominated
variable {x : IGame} (hx : x.IsUndominated)
include hx

private theorem supLeft_lt_infty' {y : IGame} (hy : y ∈ xᴸ) (hy' : leftGame (.mk y) < ∞) :
    supLeft x < ∞ := by
  obtain ⟨n, hyn⟩ := lt_infty_iff_exists_le_leftSurreal_intCast.1 hy'
  apply (leftSurreal_intCast_lt_infty (n + 1)).trans_le'
  rw [supLeft_le_iff]
  intro z hz
  by_contra! hnz
  rw [le_leftSurreal_iff, right_leftGame, Set.mem_ofPred_eq] at hyn
  rw [leftSurreal_lt_iff, left_rightGame, Set.mem_ofPred_eq] at hnz
  apply hx.not_lt_of_mem_moves_left hy hz
  grw [← Game.mk_lt_mk, hyn, ← hnz]
  simp

theorem leftGame_lt_infty : leftGame (.mk x) < ∞ := by
  induction x using moveRecOn with | ind x IH
  obtain hy | ⟨y, hy⟩ := xᴸ.eq_empty_or_nonempty
  · exact (leftGame_le_of_eq_empty hy).trans_lt (leftSurreal_zero_lt_infty)
  · obtain ⟨n, hn⟩ := lt_infty_iff_exists_le_leftSurreal_intCast.1 <|
      supLeft_lt_infty' hx hy (IH _ _ hy (hx.of_mem_moves hy))
    obtain H | H := le_or_gt (infRight x) (supLeft x)
    · rw [leftGame_eq_supLeft_of_le H]
      exact hn.trans_lt (leftSurreal_intCast_lt_infty n)
    · rw [← simplestBtwn_supLeft_infRight H, leftGame_toGame]
      obtain ha' | ha' := lt_or_ge (leftSurreal n) (infRight x)
      · refine lt_infty_of_birthday_lt ?_ (leftSurreal_ne_top _)
        grw [birthday_leftSurreal, birthday_simplestBtwn_le_of_fits (z := n)]
        · rw [Surreal.birthday_intCast, ← WithTop.coe_add_one, WithTop.coe_lt_coe,
            ← Nat.cast_add_one]
          exact NatOrdinal.natCast_lt_omega0 _
        · constructor <;> simp_all
      · have := (fits_simplestBtwn H).2
        rw [← leftSurreal_lt_iff] at this
        grw [this, ha', leftSurreal_intCast_lt_infty]

theorem rightGame_lt_infty : rightGame (.mk x) < ∞ :=
  rightGame_lt_infty_of_leftGame (leftGame_lt_infty hx)

theorem neg_infty_lt_leftGame : -∞ < leftGame (.mk x) := by
  simpa [Cut.neg_lt] using rightGame_lt_infty hx.neg

theorem neg_infty_lt_rightGame : -∞ < rightGame (.mk x) := by
  simpa [Cut.neg_lt] using leftGame_lt_infty hx.neg

theorem supLeft_lt_infty : supLeft x < ∞ := by
  obtain hx | ⟨y, hy⟩ := xᴸ.eq_empty_or_nonempty
  · simp [supLeft_of_eq_empty hx]
  · exact supLeft_lt_infty' hx hy (leftGame_lt_infty (hx.of_mem_moves hy))

theorem infRight_lt_infty (hx' : xᴿ.Nonempty) : infRight x < ∞ := by
  obtain ⟨y, hy⟩ := hx'
  exact (infRight_le_of_mem hy).trans_lt (leftGame_lt_infty (hx.of_mem_moves hy))

theorem neg_infty_lt_supLeft (hx' : xᴸ.Nonempty) : -∞ < supLeft x := by
  revert hx hx'
  simpa [Cut.neg_lt] using infRight_lt_infty (x := -x)

theorem neg_infty_lt_infRight : -∞ < infRight x := by
  revert hx
  simpa [Cut.neg_lt] using supLeft_lt_infty (x := -x)

end IsUndominated
end IGame
end

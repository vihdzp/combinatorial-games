/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Surreal.Cut.Basic
public import CombinatorialGames.Surreal.Real

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Least infinite cut

We define the cut `∞` as the smallest cut which is larger than all natural numbers, and provide a
basic API.
-/

public section
namespace Surreal
namespace Cut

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
theorem infty_lt_top : ∞ < ⊤ :=
  infty_lt_leftSurreal_omega0.trans (leftSurreal_ne_top _).lt_top

end Cut
end Surreal
end

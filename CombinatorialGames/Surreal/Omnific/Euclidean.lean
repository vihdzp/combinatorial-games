/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Surreal.Omnific.HahnSeries

/-!
# Euclidean division for omnific integers

The {name (full := Surreal.Omnific)}`Omnific` integers are not a Euclidean domain. Despite this, one
can perform a Euclidean division `a = b * q + r` with `0 ≤ r < b`. This file defines {name}`Div` and
{name}`Mod` instances for {name (full := Surreal.Omnific)}`Omnific`, which accomplish just that.
-/

public noncomputable section

namespace Surreal.Omnific

/-! ## Division -/

/-- Euclidean division, using the same convention as {name}`Int.ediv`. -/
@[no_expose]
instance : Div Omnific where
  div a b := if 0 ≤ b then ⌊(a : Surreal) / b⌋ₛ else ⌈(a : Surreal) / b⌉ₛ

theorem div_of_nonneg {a b : Omnific} (hb : 0 ≤ b) : a / b = ⌊(a : Surreal) / b⌋ₛ := ite_eq_left hb

@[simp]
protected theorem div_zero (a : Omnific) : a / 0 = 0 := by simpa using div_of_nonneg le_rfl

theorem div_of_nonpos {a b : Omnific} (hb : b ≤ 0) : a / b = ⌈(a : Surreal) / b⌉ₛ := by
  obtain rfl | hb := hb.eq_or_lt
  · simp
  · exact ite_eq_right hb.not_ge

@[simp]
protected theorem zero_div (a : Omnific) : 0 / a = 0 := by
  obtain ha | ha := le_total 0 a
  · simp [div_of_nonneg ha]
  · simp [div_of_nonpos ha]

@[simp]
protected theorem div_one (a : Omnific) : a / 1 = a := by simp [div_of_nonneg]

@[simp]
protected theorem div_neg (a b : Omnific) : a / (-b) = -(a / b) := by
  obtain hb | hb := le_total 0 b
  · rw [div_of_nonneg hb, div_of_nonpos (neg_nonpos.2 hb)]
    simp [div_neg]
  · rw [div_of_nonpos hb, div_of_nonneg (neg_nonneg.2 hb)]
    simp [div_neg]

theorem div_eq_zero {a b : Omnific} (ha : 0 ≤ a) (hab : a < |b|) : a / b = 0 := by
  obtain hb | rfl | hb := lt_trichotomy 0 b
  · rw [div_of_nonneg hb.le, floor_eq_iff, coe_zero, zero_add]
    refine ⟨div_nonneg (mod_cast ha) (mod_cast hb.le), ?_⟩
    rwa [div_lt_iff₀ (mod_cast hb), one_mul, coe_lt_coe, ← abs_of_pos hb]
  · simp
  · rw [div_of_nonpos hb.le, ceil_eq_iff, coe_zero, zero_sub]
    refine ⟨?_, div_nonpos_of_nonneg_of_nonpos (mod_cast ha) (mod_cast hb.le)⟩
    rwa [lt_div_iff_of_neg (mod_cast hb), neg_one_mul, ← coe_neg, coe_lt_coe, ← abs_of_neg hb]

theorem mul_div_cancel_left {a b : Omnific} (ha : a ≠ 0) : a * b / a = b := by
  obtain ha | ha := ha.lt_or_gt
  · rw [div_of_nonpos ha.le, coe_mul, mul_div_cancel_left₀ _ (mod_cast ha.ne), ceil_coe]
  · rw [div_of_nonneg ha.le, coe_mul, mul_div_cancel_left₀ _ (mod_cast ha.ne'), floor_coe]

theorem mul_div_cancel_right {a b : Omnific} (hb : b ≠ 0) : a * b / b = a := by
  rw [mul_comm, mul_div_cancel_left hb]

protected theorem div_self {a : Omnific} (ha : a ≠ 0) : a / a = 1 := by
  simpa using mul_div_cancel_left (b := 1) ha

theorem mul_add_div_left {a b c : Omnific} (ha : a ≠ 0) : (a * b + c) / a = b + c / a := by
  obtain ha | ha := ha.lt_or_gt
  · rw [div_of_nonpos ha.le, coe_add, coe_mul, add_div, mul_div_cancel_left₀ _ (mod_cast ha.ne),
      ceil_coe_add, div_of_nonpos ha.le]
  · rw [div_of_nonneg ha.le, coe_add, coe_mul, add_div, mul_div_cancel_left₀ _ (mod_cast ha.ne'),
      floor_coe_add, div_of_nonneg ha.le]

theorem mul_add_div_right {a b c : Omnific} (hb : b ≠ 0) : (a * b + c) / b = a + c / b := by
  rw [mul_comm, mul_add_div_left hb]

theorem add_mul_div_left {a b c : Omnific} (hb : b ≠ 0) : (a + b * c) / b = a / b + c := by
  rw [add_comm, mul_add_div_left hb, add_comm]

theorem add_mul_div_right {a b c : Omnific} (hc : c ≠ 0) : (a + b * c) / c = a / c + b := by
  rw [add_comm, mul_add_div_right hc, add_comm]

theorem mul_sub_div_left {a b c : Omnific} (ha : a ≠ 0) : (a * b - c) / a = b + -c / a := by
  rw [sub_eq_add_neg, mul_add_div_left ha]

theorem mul_sub_div_right {a b c : Omnific} (hb : b ≠ 0) : (a * b - c) / b = a + -c / b := by
  rw [sub_eq_add_neg, mul_add_div_right hb]

theorem sub_mul_div_left {a b c : Omnific} (hb : b ≠ 0) : (a - b * c) / b = a / b - c := by
  rw [sub_eq_add_neg, ← mul_neg, add_mul_div_left hb, sub_eq_add_neg]

theorem sub_mul_div_right {a b c : Omnific} (hc : c ≠ 0) : (a - b * c) / c = a / c - b := by
  rw [sub_eq_add_neg, ← neg_mul, add_mul_div_right hc, sub_eq_add_neg]

private theorem intCast_div' (m : ℤ) (n : ℕ) : (m / n : ℤ) = (m / n : Omnific) := by
  rw [div_of_nonneg n.cast_nonneg, ← Rat.floor_intCast_div_natCast, ← floor_ratCast]
  simp

@[simp, norm_cast]
theorem intCast_div (m n : ℤ) : (m / n : ℤ) = (m / n : Omnific) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [Int.cast_natCast, intCast_div']
  · rw [Int.ediv_neg, Int.cast_neg, Int.cast_neg, Omnific.div_neg, Int.cast_natCast, intCast_div']

@[simp, norm_cast]
theorem natCast_div (m n : ℕ) : (m / n : ℕ) = (m / n : Omnific) := by
  rw [← Int.cast_natCast m, ← Int.cast_natCast n, ← intCast_div, ← Int.natCast_div,
    Int.cast_natCast]

/-! ## Remainder -/

/-- Euclidean remainder, using the same convention as {name}`Int.emod`. -/
@[no_expose]
instance : Mod Omnific where
  mod a b := a - b * (a / b)

theorem mod_def (a b : Omnific) : a % b = a - b * (a / b) := (rfl)

@[simp]
theorem zero_mod (b : Omnific) : 0 % b = 0 := by simp [mod_def]
@[simp]
theorem mod_zero (a : Omnific) : a % 0 = a := by simp [mod_def]

@[simp]
theorem mod_one (a : Omnific) : a % 1 = 0 := by simp [mod_def]

theorem mod_add_mul_div (a b : Omnific) : a % b + b * (a / b) = a := sub_add_cancel ..

theorem mod_add_div_mul (a b : Omnific) : a % b + (a / b) * b = a := by
  rw [mul_comm, mod_add_mul_div]

@[simp]
theorem mod_neg (a b : Omnific) : a % (-b) = a % b := by simp [mod_def]

theorem mod_eq_left {a b : Omnific} (ha : 0 ≤ a) (hab : a < |b|) : a % b = a := by
  rw [mod_def, div_eq_zero ha hab, mul_zero, sub_zero]

theorem mod_nonneg {a b : Omnific} (hb : b ≠ 0) : 0 ≤ a % b := by
  rw [mod_def, sub_nonneg, ← coe_le_coe, coe_mul]
  obtain hb | hb := hb.lt_or_gt
  · rw [div_of_nonpos hb.le]
    apply (mul_le_mul_of_nonpos_left (le_ceil _) (mod_cast hb.le)).trans
    rw [mul_div_cancel₀ _ (mod_cast hb.ne)]
  · rw [div_of_nonneg hb.le]
    apply (mul_le_mul_of_nonneg_left (floor_le _) (mod_cast hb.le)).trans
    rw [mul_div_cancel₀ _ (mod_cast hb.ne')]

theorem mod_lt {a b : Omnific} (hb : b ≠ 0) : a % b < |b| := by
  rw [mod_def, ← coe_lt_coe, coe_sub, coe_mul, sub_lt_comm]
  obtain hb | hb := hb.lt_or_gt
  · rw [div_of_nonpos hb.le]
    grw [← mul_lt_mul_of_neg_left (ceil_lt_add_one _) (mod_cast hb)]
    rw [mul_add, mul_one, mul_div_cancel₀ _ (mod_cast hb.ne), abs_of_neg hb, coe_neg,
      sub_neg_eq_add]
  · rw [div_of_nonneg hb.le]
    grw [← mul_lt_mul_of_pos_left (sub_one_lt_floor _) (mod_cast hb)]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ (mod_cast hb.ne'), abs_of_pos hb]

@[simp]
theorem mul_mod_left (a b : Omnific) : (a * b) % a = 0 := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · rw [mod_def, mul_div_cancel_left ha, sub_self]

@[simp]
theorem mul_mod_right (a b : Omnific) : (a * b) % b = 0 := by rw [mul_comm, mul_mod_left]

@[simp]
theorem mod_self (a : Omnific) : a % a = 0 := by simpa using mul_mod_left a 1

@[simp]
theorem mul_add_mod_left (a b c : Omnific) : (a * b + c) % a = c % a := by
  obtain rfl | ha := eq_or_ne a 0
  · simp
  · rw [mod_def, mul_add_div_left ha, mod_def]
    ring

@[simp]
theorem mul_add_mod_right (a b c : Omnific) : (a * b + c) % b = c % b := by
  rw [mul_comm, mul_add_mod_left]

@[simp]
theorem add_mul_mod_left (a b c : Omnific) : (a + b * c) % b = a % b := by
  rw [add_comm, mul_add_mod_left]

@[simp]
theorem add_mul_mod_right (a b c : Omnific) : (a + b * c) % c = a % c := by
  rw [add_comm, mul_add_mod_right]

@[simp]
theorem mul_sub_mod_left (a b c : Omnific) : (a * b - c) % a = -c % a := by
  rw [sub_eq_add_neg, mul_add_mod_left]

@[simp]
theorem mul_sub_mod_right (a b c : Omnific) : (a * b - c) % b = -c % b := by
  rw [sub_eq_add_neg, mul_add_mod_right]

@[simp]
theorem sub_mul_mod_left (a b c : Omnific) : (a - b * c) % b = a % b := by
  rw [sub_eq_add_neg, ← mul_neg, add_mul_mod_left]

@[simp]
theorem sub_mul_mod_right (a b c : Omnific) : (a - b * c) % c = a % c := by
  rw [sub_eq_add_neg, ← neg_mul, add_mul_mod_right]

@[simp, norm_cast]
theorem intCast_mod (m n : ℤ) : (m % n : ℤ) = (m % n : Omnific) := by
  rw [mod_def, Int.emod_def]
  norm_cast

@[simp, norm_cast]
theorem natCast_mod (m n : ℕ) : (m % n : ℕ) = (m % n : Omnific) := by
  rw [← Int.cast_natCast m, ← Int.cast_natCast n, ← intCast_mod, ← Int.natCast_emod,
    Int.cast_natCast]

/-! ## Divisibility -/

theorem dvd_iff_isOmnific_div {a b : Omnific} (hb : b ≠ 0) : b ∣ a ↔ IsOmnific (a / b) := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [coe_mul, mul_div_cancel_left₀ _ (mod_cast hb)]
    exact q.prop
  · refine fun h ↦ ⟨.mk _ h, ?_⟩
    rw [← coe_inj, coe_mul, coe_mk, mul_div_cancel₀ _ (mod_cast hb)]

theorem dvd_iff_mod_eq_zero {a b : Omnific} : b ∣ a ↔ a % b = 0 := by
  obtain rfl | hb := eq_or_ne b 0
  · simp
  rw [mod_def, sub_eq_zero, ← coe_inj, coe_mul]
  nth_rw 1 [← mul_div_cancel₀ (G₀ := Surreal) (b := b) a (mod_cast hb)]
  rw [mul_right_inj' (mod_cast hb)]
  obtain hb | hb := hb.lt_or_gt
  · rw [div_of_nonpos hb.le, eq_comm, ceil_eq_self_iff, dvd_iff_isOmnific_div hb.ne]
  · rw [div_of_nonneg hb.le, eq_comm, floor_eq_self_iff, dvd_iff_isOmnific_div hb.ne']

/-- The quotient and remainder of the Euclidean division are uniquely determined. -/
theorem div_mod_unique {a b q r : Omnific} (hb : b ≠ 0)
    : a / b = q ∧ a % b = r ↔ r + b * q = a ∧ 0 ≤ r ∧ r < |b| := by
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨mod_add_mul_div a b, mod_nonneg hb, mod_lt hb⟩
  · rintro ⟨rfl, hr, hrb⟩
    constructor
    · rw [add_mul_div_left hb, div_eq_zero hr hrb, zero_add]
    · rw [add_mul_mod_left, mod_eq_left hr hrb]

@[simp, norm_cast]
theorem intCast_dvd (m n : ℤ) : (m : Omnific) ∣ n ↔ m ∣ n := by
  rw [dvd_iff_mod_eq_zero, ← intCast_mod, Int.cast_eq_zero, Int.dvd_iff_emod_eq_zero]

@[simp, norm_cast]
theorem natCast_dvd (m n : ℕ) : (m : Omnific) ∣ n ↔ m ∣ n := by
  rw [dvd_iff_mod_eq_zero, ← natCast_mod, Nat.cast_eq_zero, Nat.dvd_iff_mod_eq_zero]

/--
This was, until recently, an open problem. See {url}`https://github.com/gaearon/conway-refinement`
for a proof.
-/
theorem_wanted decompositionMonoid_omnific : DecompositionMonoid Omnific

end Surreal.Omnific
end

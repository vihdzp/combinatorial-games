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
instance : Div Omnific where
  div a b := if 0 ≤ b then ⌊(a : Surreal) / b⌋ₛ else ⌈(a : Surreal) / b⌉ₛ

theorem div_of_nonneg {a b : Omnific} (hb : 0 ≤ b) : a / b = ⌊(a : Surreal) / b⌋ₛ := ite_eq_left hb

@[simp]
theorem div_zero (a : Omnific) : a / 0 = 0 := by simpa using div_of_nonneg le_rfl

theorem div_of_nonpos {a b : Omnific} (hb : b ≤ 0) : a / b = ⌈(a : Surreal) / b⌉ₛ := by
  obtain rfl | hb := hb.eq_or_lt
  · simp
  · exact ite_eq_right hb.not_ge

@[simp]
theorem zero_div (a : Omnific) : 0 / a = 0 := by
  obtain ha | ha := le_total 0 a
  · simp [div_of_nonneg ha]
  · simp [div_of_nonpos ha]

@[simp]
protected theorem div_neg (a b : Omnific) : a / (-b) = -(a / b) := by
  obtain hb | hb := le_total 0 b
  · rw [div_of_nonneg hb, div_of_nonpos (neg_nonpos.2 hb)]
    simp [div_neg]
  · rw [div_of_nonpos hb, div_of_nonneg (neg_nonneg.2 hb)]
    simp [div_neg]

private theorem coe_intCast_div' (m : ℤ) (n : ℕ) : (m / n : ℤ) = (m / n : Omnific) := by
  rw [div_of_nonneg n.cast_nonneg, ← Rat.floor_intCast_div_natCast, ← floor_ratCast]
  simp

@[simp, norm_cast]
theorem coe_intCast_div (m n : ℤ) : (m / n : ℤ) = (m / n : Omnific) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [Int.cast_natCast, coe_intCast_div']
  · rw [Int.ediv_neg, Int.cast_neg, Int.cast_neg, Omnific.div_neg, Int.cast_natCast,
      coe_intCast_div']

@[simp, norm_cast]
theorem coe_natCast_div (m n : ℕ) : (m / n : ℕ) = (m / n : Omnific) := by
  rw [← Int.cast_natCast m, ← Int.cast_natCast n, ← coe_intCast_div, ← Int.natCast_div,
    Int.cast_natCast]

/-! ## Remainder -/

/-- Euclidean remainder, using the same convention as {name}`Int.emod`. -/
instance : Mod Omnific where
  mod a b := a - b * (a / b)

theorem mod_def (a b : Omnific) : a % b = a - b * (a / b) := rfl

@[simp]
theorem zero_mod (b : Omnific) : 0 % b = 0 := by simp [mod_def]
@[simp]
theorem mod_zero (a : Omnific) : a % 0 = a := by simp [mod_def]

theorem mod_add_mul_div (a b : Omnific) : a % b + b * (a / b) = a := sub_add_cancel ..

theorem mod_add_div_mul (a b : Omnific) : a % b + (a / b) * b = a := by
  rw [mul_comm, mod_add_mul_div]

@[simp]
theorem mod_neg (a b : Omnific) : a % (-b) = a % b := by simp [mod_def]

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

end Surreal.Omnific
end

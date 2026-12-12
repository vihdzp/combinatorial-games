/-
Copyright (c) 2025 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios, Aaron Liu
-/
module

public import CombinatorialGames.Surreal.Birthday.Dyadic
public import CombinatorialGames.Surreal.Real

import CombinatorialGames.Surreal.Birthday.Cut
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Birthdays of real numbers

We show that real numbers which are not dyadic have birthday `ω`.
-/

public section

open Ordinal

@[simp]
theorem IGame.birthday_realCast (x : ℝ) : IGame.birthday x = .of ω := by
  apply le_antisymm
  · simp [birthday_le_iff]
  · apply le_of_forall_lt
    simp_rw [NatOrdinal.lt_omega0, forall_exists_index, forall_eq_apply_imp_iff]
    intro n
    obtain ⟨m, hm⟩ := exists_nat_gt (max (n : ℝ) x)
    rw [max_lt_iff, Nat.cast_lt] at hm
    grw [hm.1, ← birthday_natCast]
    refine (birthday_lt_of_mem_moves (p := right) ?_).le
    simpa using hm.2

theorem Surreal.birthday_realCast_of_not_dyadic {x : ℝ} (hx : x ∉ Set.range ((↑) : Dyadic → _)) :
    Surreal.birthday x = .of ω := by
  apply le_antisymm
  · grw [← Surreal.mk_real_toIGame, birthday_mk_le, IGame.birthday_realCast]
  · contrapose! hx
    rw [birthday_lt_omega0_iff] at hx
    rw [Set.mem_range] at hx ⊢
    exact_mod_cast hx

@[simp]
theorem Game.birthday_realCast (x : ℝ) : Game.birthday x = Surreal.birthday x := by
  rw [← Real.toGame_toSurreal, Surreal.birthday_toGame]

theorem Surreal.birthday_ratCast_of_not_dyadic {x : ℚ} (hx : x ∉ Set.range Dyadic.toRat) :
    Surreal.birthday x = .of ω := by
  rw [← Real.toSurreal_ratCast]
  apply birthday_realCast_of_not_dyadic
  rw [Set.mem_range] at hx ⊢
  exact_mod_cast hx

@[simp]
theorem Game.birthday_ratCast (x : ℚ) : Game.birthday x = Surreal.birthday x := by
  rw [← Surreal.toGame_ratCast, Surreal.birthday_toGame]

example : Surreal.birthday (1 / 3) = .of ω := by
  rw [show (1 / 3 : Surreal) = (3⁻¹ : ℚ) by simp]
  apply Surreal.birthday_ratCast_of_not_dyadic
  decide +kernel

end

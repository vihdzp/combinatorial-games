/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Surreal.Omnific.HahnSeries
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.NumberTheory.Real.Irrational

/-!
# Omnific integers are not integrally closed

We prove that the omnific integers are not integrally closed. If {given}`x : ℝ` is integral over
{name}`Rat` but not an integer, then {name}`x` as a `Surreal` is integral over `Surreal.Omnific` and
within its fraction field, but not integral.

In particular, omnific integers are also *not* a GCD domain, a unique factorization domain, or a
principal ideal domain.
-/

public noncomputable section

namespace Surreal.Omnific

open Polynomial in
theorem not_isIntegrallyClosed : ¬ IsIntegrallyClosed Omnific := by
  rw [isIntegrallyClosed_iff Surreal]
  push Not
  refine ⟨Real.sqrt 2, ⟨X ^ 2 - C 2, ?_, ?_⟩, ?_⟩
  · monicity!
  · simp [← Real.toSurreal_pow]
  · simp_rw [algebraMap_def, OrderRingHom.coe_toRingHom, coeOrderRingHom_toFun]
    intro y hy
    have hy' := hy ▸ y.prop
    rw [isOmnific_realCast_iff] at hy'
    obtain ⟨n, hn⟩ := hy'
    exact (irrational_sqrt_two.ne_int n).symm hn

theorem not_isGCDMonoid : ¬ IsGCDMonoid Omnific := by
  intro
  apply not_isIntegrallyClosed
  infer_instance

theorem not_isUniqueFactorizationMonoid : ¬ UniqueFactorizationMonoid Omnific := by
  intro
  apply not_isIntegrallyClosed
  infer_instance

theorem not_isPrincipalIdealRing : ¬ IsPrincipalIdealRing Omnific := by
  intro
  apply not_isIntegrallyClosed
  infer_instance

end Surreal.Omnific
end

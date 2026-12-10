module
/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/

public import Mathlib.SetTheory.Ordinal.Univ

/-!
# Missing ordinal API
-/

universe u v

public section
namespace Ordinal

@[simp]
theorem enum_le_enum'' {α : Type*} [LinearOrder α] [WellFoundedLT α]
    {o₁ o₂ : Set.Iio (typeLT α)} :
    enum (· < ·) o₁ ≤ enum (α := α) (· < ·) o₂ ↔ o₁ ≤ o₂ := by
  rw [← enum_le_enum, not_lt]

@[simp]
theorem type_univ {α : Type*} [LinearOrder α] [WellFoundedLT α] :
    typeLT (Set.univ (α := α)) = typeLT α :=
  OrderIso.Set.univ.ordinalType_congr

theorem lift_type_le_of_strictMono {α : Type u} {β : Type v}
    [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
    {f : α → β} (hf : StrictMono f) :
    lift.{v} (typeLT α) ≤ lift.{u} (typeLT β) := by
  rw [lift_type_le.{u, v, 0}]
  exact ⟨(RelEmbedding.ofMonotone f hf).collapse⟩

theorem type_le_of_strictMono {α β : Type u}
    [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
    {f : α → β} (hf : StrictMono f) :
    typeLT α ≤ typeLT β := by
  simpa using lift_type_le_of_strictMono hf

theorem lift_type_le_of_surjective {α : Type u} {β : Type v}
    [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
    {f : α → β} (hf : Monotone f) (hf' : f.Surjective) :
    lift.{u} (typeLT β) ≤ lift.{v} (typeLT α) := by
  rw [← type_univ, ← hf'.range_eq]
  exact lift_type_le_of_strictMono (Set.rangeSplitting_strictMono hf)

theorem type_le_of_surjective {α β : Type u}
    [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
    {f : α → β} (hf : Monotone f) (hf' : f.Surjective) :
    typeLT β ≤ typeLT α := by
  simpa using lift_type_le_of_surjective hf hf'

attribute [gcongr] Ordinal.lift_le Ordinal.lift_lt

theorem lift_lt_univ (o : Ordinal) : lift.{u + 1, u} o < univ.{u, u + 1} :=
  Ordinal.liftPrincipalSeg.lt_top o

@[simp]
theorem lift_lt_univ' (o : Ordinal) : lift.{max (u + 1) v, u} o < univ.{u, v} :=
  Ordinal.liftPrincipalSeg.lt_top o

theorem lift_le_univ (o : Ordinal) : lift.{u + 1, u} o ≤ univ.{u, u + 1} :=
  (lift_lt_univ o).le

@[simp]
theorem lift_le_univ' (o : Ordinal) : lift.{max (u + 1) v, u} o ≤ univ.{u, v} :=
  (lift_lt_univ' o).le

theorem lt_univ {o} : o < univ.{u, u + 1} ↔ ∃ c', lift.{u + 1, u} c' = o := by
  simpa using (Ordinal.liftPrincipalSeg.{u, u + 1}.mem_range_iff_rel).symm

theorem lt_univ' {o} : o < univ.{u, v} ↔ ∃ c', lift.{max (u + 1) v, u} c' = o := by
  simpa using (Ordinal.liftPrincipalSeg.{u, v}.mem_range_iff_rel).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Principal segment embedding sending `x : Ordinal` to `lift x`, and `⊤` to `univ`. -/
def withTopPrincipalSeg : WithTop Ordinal.{u} <i Ordinal.{max (u + 1) v} where
  toFun := WithTop.recTopCoe univ.{u, v} lift.{max (u + 1) v, u}
  inj' x y := by
    cases x <;> cases y
    · simp
    · simpa using (lift_lt_univ' _).ne'
    · simpa using (lift_lt_univ' _).ne
    · simp
  map_rel_iff' {x y} := by
    cases x <;> cases y
    · simp
    · simp
    · simp
    · simp
  top := univ.{u, v} + 1
  mem_range_iff_rel' a := by
    rw [Order.lt_add_one_iff, le_iff_lt_or_eq, lt_univ', Set.mem_range, WithTop.exists, or_comm]
    apply or_congr
    · simp
    · simp [eq_comm]

@[simp]
theorem top_withTopPrincipalSeg : withTopPrincipalSeg.{u, v}.top = univ.{u, v} + 1 :=
  (rfl)

@[simp]
theorem withTopPrincipalSeg_coe (x : Ordinal.{u}) :
    withTopPrincipalSeg.{u, v} x = lift.{max (u + 1) v} x :=
  (rfl)

@[simp]
theorem withTopPrincipalSeg_top : withTopPrincipalSeg.{u, v} ⊤ = univ.{u, v} :=
  (rfl)

@[simp]
theorem withTopPrincipalSeg_le_lift {x : WithTop Ordinal.{u}} {y : Ordinal.{u}} :
    withTopPrincipalSeg.{u, v} x ≤ lift.{max (u + 1) v} y ↔ x ≤ y := by
  cases x <;> simp

@[simp]
theorem withTopPrincipalSeg_lt_lift {x : WithTop Ordinal.{u}} {y : Ordinal.{u}} :
    withTopPrincipalSeg.{u, v} x < lift.{max (u + 1) v} y ↔ x < y := by
  cases x <;> simp

@[simp]
theorem withTopPrincipalSeg_le_univ {x : WithTop Ordinal.{u}} :
    withTopPrincipalSeg.{u, v} x ≤ univ.{u, v} := by
  simpa using withTopPrincipalSeg.lt_top x

theorem type_setOfPred_lt_withTop (x : WithTop Ordinal.{u}) :
    typeLT {y : Ordinal | y < x} = withTopPrincipalSeg.{u, u + 1} x := by
  cases x with
  | top =>
    suffices {y : Ordinal | y < (⊤ : WithTop Ordinal)} = .univ by rw [this]; simp
    simp
  | coe x =>
    suffices {y : Ordinal | (y : WithTop Ordinal) < x} = Set.Iio x by rw [this]; simp
    simp [Set.Iio_def]

end Ordinal
end

/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.SetTheory.Ordinal.Univ

/-!
# Missing ordinal API
-/

universe u v

open Set

public noncomputable section

namespace InitialSeg
variable {α β : Type*} [LinearOrder α] [PartialOrder β]

set_option backward.isDefEq.respectTransparency.types false in
/-- Given an initial segment `f : α ≤i β`, construct an order isomorphism between
`Iio x` and `Iio (f x)`. -/
@[expose]
def IioOrderIso (f : α ≤i β) (x : α) : Iio x ≃o Iio (f x) :=
  ⟨.ofBijective (fun y ↦ ⟨_, f.strictMono y.prop⟩) ⟨?_, ?_⟩, ?_⟩
where finally
  · intro; simp
  · intro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := f.mem_range_of_le hy.le
    exact ⟨⟨y, f.monotone.reflect_lt hy⟩, rfl⟩
  · simp

@[simp]
theorem IioOrderIso_apply (f : α ≤i β) (x : α) (y : Iio x) :
    IioOrderIso f x y = ⟨_, f.strictMono y.prop⟩ :=
  rfl

theorem IioOrderIso_symm_apply (f : α ≤i β) (x : α) {y : α} (hy : y < x) :
    (IioOrderIso f x).symm ⟨f y, f.strictMono hy⟩ = ⟨y, hy⟩ :=
  (IioOrderIso f x).symm_apply_apply ⟨y, hy⟩

end InitialSeg

namespace Ordinal

theorem lift_typein_apply {α : Type u} {β : Type v} {r : α → α → Prop} {s : β → β → Prop}
    [IsWellOrder α r] [IsWellOrder β s]
    (f : InitialSeg r s) (a : α) : lift.{u} (typein s (f a)) = lift.{v} (typein r a) := by
  change f.trans (InitialSeg.trans (typein s : InitialSeg s _) liftInitialSeg) a =
    (typein r : InitialSeg r _).trans liftInitialSeg a
  congr 1
  subsingleton

theorem _root_.OrderIso.lift_ordinalType_congr {α : Type u} {β : Type v}
    [LinearOrder α] [LinearOrder β]
    [WellFoundedLT α] [WellFoundedLT β] (h : α ≃o β) : lift.{v} (typeLT α) = lift.{u} (typeLT β) :=
  h.toRelIsoLT.ordinal_lift_type_eq

variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

@[simp]
theorem enum_le_enum'' {o₁ o₂ : Iio (typeLT α)} :
    enum (· < ·) o₁ ≤ enum (α := α) (· < ·) o₂ ↔ o₁ ≤ o₂ := by
  rw [← enum_le_enum, not_lt]

@[simp]
theorem type_univ : typeLT (Set.univ (α := α)) = typeLT α :=
  OrderIso.Set.univ.ordinalType_congr

/-- Who knows why `congr` refuses to do this for us. -/
theorem type_set_congr {s t : Set α} (h : s = t) : typeLT s = typeLT t := by
  subst h
  rfl

theorem lift_strictMono : StrictMono lift.{u, v} :=
  fun _ _ h ↦ lift_lt.2 h

theorem lift_type_image {β : Type v} [LinearOrder β] [WellFoundedLT β]
    {f : α → β} (hf : StrictMono f) (s : Set α) :
    lift.{u} (typeLT (f '' s)) = lift.{v} (typeLT s) :=
  (hf.strictMonoOn s).orderIso.lift_ordinalType_congr.symm

theorem type_image {β : Type u} [LinearOrder β] [WellFoundedLT β]
    {f : α → β} (hf : StrictMono f) (s : Set α) :
    typeLT (f '' s) = typeLT s := by
  simpa using lift_type_image hf s

theorem lift_type_le_of_strictMono {β : Type v} [LinearOrder β] [WellFoundedLT β]
    {f : α → β} (hf : StrictMono f) :
    lift.{v} (typeLT α) ≤ lift.{u} (typeLT β) := by
  rw [lift_type_le.{u, v, 0}]
  exact ⟨(RelEmbedding.ofMonotone f hf).collapse⟩

theorem type_le_of_strictMono {β : Type u} [LinearOrder β] [WellFoundedLT β]
    {f : α → β} (hf : StrictMono f) :
    typeLT α ≤ typeLT β := by
  simpa using lift_type_le_of_strictMono hf

theorem lift_type_le_of_surjective {β : Type v} [LinearOrder β] [WellFoundedLT β]
    {f : α → β} (hf : Monotone f) (hf' : f.Surjective) :
    lift.{u} (typeLT β) ≤ lift.{v} (typeLT α) := by
  rw [← type_univ, ← hf'.range_eq]
  exact lift_type_le_of_strictMono (rangeSplitting_strictMono hf)

theorem type_le_of_surjective {β : Type u} [LinearOrder β] [WellFoundedLT β]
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
    rw [Order.lt_add_one_iff, le_iff_lt_or_eq, lt_univ', mem_range, WithTop.exists, or_comm]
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
theorem withTopPrincipalSeg_zero : withTopPrincipalSeg.{u, v} 0 = 0 := by
  simpa using withTopPrincipalSeg_coe 0

@[simp]
theorem withTopPrincipalSeg_one : withTopPrincipalSeg.{u, v} 1 = 1 :=by
  simpa using withTopPrincipalSeg_coe 1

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
    suffices {y : Ordinal | (y : WithTop Ordinal) < x} = Iio x by rw [this]; simp
    simp [Iio_def]

set_option backward.isDefEq.respectTransparency.types false in
/-- The interval `Iio univ.{u, v}` is order equivalent to the ordinals. -/
@[expose]
def IioUnivEquiv : Iio univ.{u, v} ≃o Ordinal.{u} :=
  .symm ⟨.ofBijective (fun x ↦ ⟨lift.{max (u + 1) v} x, by simp⟩) ⟨?_, ?_⟩, ?_⟩
where finally
  · intro _; simp
  · intro ⟨a, ha⟩
    simpa [lt_univ'] using ha
  · simp

@[simp]
theorem IioUnivEquiv_symm_apply (x : Ordinal.{u}) :
    IioUnivEquiv.{u, v}.symm x = lift.{max (u + 1) v} x :=
  rfl

@[simp]
theorem IioUnivEquiv_lift (x : Ordinal.{u}) :
    IioUnivEquiv.{u, v} ⟨lift.{max (u + 1) v} x, by simp⟩ = x :=
  IioUnivEquiv.apply_symm_apply x

set_option backward.isDefEq.respectTransparency.types false in
/-- The intervals `Iio o` and `Iio (lift o)` are order equivalent. -/
@[expose]
def IioLiftEquiv (o : Ordinal.{u}) : Iio (lift.{v} o) ≃o Iio o :=
  .symm ⟨.ofBijective (fun x ↦ ⟨lift.{v} x, by cases x; simpa⟩) ⟨?_, ?_⟩, ?_⟩
where finally
  · intro _; simp
  · intro ⟨a, ha⟩
    simpa [lt_lift_iff] using ha
  · simp

@[simp]
theorem IioLiftEquiv_symm_apply (o : Ordinal.{u}) (x) :
    (IioLiftEquiv.{u, v} o).symm x = ⟨lift.{v} x, by cases x; simpa⟩ :=
  rfl

@[simp]
theorem IioLiftEquiv_lift (o : Ordinal.{u}) {x} (hx : x < o) :
    IioLiftEquiv.{u, v} o ⟨lift.{v} x, by simpa⟩ = ⟨x, hx⟩ :=
  (IioLiftEquiv o).apply_symm_apply ⟨x, hx⟩

end Ordinal
end

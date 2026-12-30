/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Nimber.SimplestExtension.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

import Mathlib.SetTheory.Ordinal.CantorNormalForm

set_option doc.verso.suggestions true

/-!
# Nimbers as finitely supported functions

We prove that if {given (type := "Nimber")}`b` is a field, then the base-{name}`b` Cantor normal
form of a nimber respects addition, when viewed as a formal sum of powers of {name}`b`.
-/

universe u

/-! ## For Mathlib -/

namespace Ordinal

theorem cantorCoeff_lt {b : Ordinal} (hb : 1 < b) (o e : Ordinal) : cantorCoeff b o e < b := by
  by_cases he : e ∈ (cantorNF b o).map Prod.fst
  · rw [List.mem_map, Prod.exists] at he
    obtain ⟨c, _, hc, rfl⟩ := he
    rw [cantorCoeff_of_mem hc]
    exact snd_lt_of_mem_cantorNF hb hc
  · rw [cantorCoeff_of_notMem he]
    exact hb.pos

theorem support_cantorCoeff_subset {b o x : Ordinal} (hx : x < b ^ o)
    : ((cantorCoeff b x).support : Set _) ⊆ Set.Iio o := by
  obtain rfl | hb := eq_zero_or_pos b
  · have := hx.trans_le (zero_opow_le _)
    simp_all
  intro e
  rw [SetLike.mem_coe, Finsupp.mem_support_iff, Set.mem_Iio]
  contrapose!
  exact fun he ↦ cantorCoeff_eq_zero_of_lt (hx.trans_le (opow_le_opow_right hb he))

end Ordinal

namespace Finsupp
variable {M N α : Type*} [AddZeroClass M] [AddZeroClass N]

theorem mapRange_single_add_of_notMem_support
    {f : M → N} {g : α →₀ M} {hf : f 0 = 0} {a : α} {b : M} (hg : a ∉ g.support)
    : mapRange f hf (single a b + g) = single a (f b) + mapRange f hf g := by
  ext e
  obtain rfl | he := eq_or_ne e a
  · rw [notMem_support_iff] at hg
    simp_all
  · simp [he]

end Finsupp

public noncomputable section

namespace Nimber
variable (b : Nimber) (hb : IsField b)

open Finsupp Ordinal Set

/--
For {given}`e : Ordinal`, {lean}`toFinsupp b hb x e` returns the cantorCoefficient of
{lean}`b.val ^ e` in {name}`x`. This is a specialization of {name}`Ordinal.cantorCoeff`.
-/
@[pp_nodot]
def toFinsupp (x : Nimber) : Ordinal →₀ hb.toSubfield :=
  (cantorCoeff b.val x.val).mapRange
    (fun z ↦ if h : z < b.val then ⟨z, h⟩ else 0)
    (dite_eq_left hb.pos)

@[simp]
private theorem toFinsupp_apply (x : Nimber) (e : Ordinal)
    : toFinsupp b hb x e = ⟨∗(cantorCoeff b.val x.val e), cantorCoeff_lt hb.one_lt _ e⟩ :=
  dite_eq_left ..

@[simp]
theorem toFinsupp_zero : toFinsupp b hb 0 = 0 := by ext; simp

theorem support_toFinsupp_subset {o : Ordinal} {x : Nimber} (hx : x < ∗(b.val ^ o))
    : SetLike.coe (toFinsupp b hb x).support ⊆ Iio o :=
  (SetLike.coe_subset_coe.2 (support_mapRange ..)).trans (support_cantorCoeff_subset hx)

/--
Add a linear combination of ordinal powers of {name}`b` to create a nimber. This is a specialization
of {name}`Ordinal.cantorEval`.
-/
@[pp_nodot]
def ofFinsupp (x : Ordinal →₀ hb.toSubfield) : Nimber :=
  ∗(cantorEval b.val (x.mapRange (fun e ↦ e.val.val) (id <| by simp)))

@[simp]
theorem ofFinsupp_zero : ofFinsupp b hb 0 = 0 := by simp [ofFinsupp]

theorem ofFinsupp_lt
    {o : Ordinal} {x : Ordinal →₀ hb.toSubfield} (hf : SetLike.coe x.support ⊆ Iio o)
    : ofFinsupp b hb x < ∗(b.val ^ o) := by
  apply cantorEval_lt
  · simp
  · aesop

@[simp]
theorem toFinsupp_ofFinsupp (x) : toFinsupp b hb (ofFinsupp b hb x) = x := by
  ext e
  simp only [ofFinsupp, toFinsupp_apply, val_of]
  rw [cantorCoeff_cantorEval] <;> simp

@[simp]
theorem ofFinsupp_toFinsupp (x) : ofFinsupp b hb (toFinsupp b hb x) = x := by
  rw [ofFinsupp, of_eq_iff]
  convert cantorEval_cantorCoeff ..
  ext
  simp

theorem toFinsupp_injective : Function.Injective (toFinsupp b hb) :=
  Function.LeftInverse.injective (ofFinsupp_toFinsupp b hb)

theorem ofFinsupp_injective : Function.Injective (ofFinsupp b hb) :=
  Function.LeftInverse.injective (toFinsupp_ofFinsupp b hb)

@[simp]
theorem toFinsupp_inj {x y} : toFinsupp b hb x = toFinsupp b hb y ↔ x = y :=
  (toFinsupp_injective b hb).eq_iff

@[simp]
theorem ofFinsupp_inj {x y} : ofFinsupp b hb x = ofFinsupp b hb y ↔ x = y :=
  (ofFinsupp_injective b hb).eq_iff

set_option backward.isDefEq.respectTransparency.types false in
theorem ofFinsupp_def (x)
    : ofFinsupp b hb x = x.linearCombination hb.toSubfield fun o ↦ ∗(val b ^ o) := by
  induction x using induction_on_max with
  | zero => simp
  | single_add o x f hf hx IH =>
    rw [ofFinsupp, mapRange_single_add_of_notMem_support (by contrapose! hf; use o),
      cantorEval_single_add, (hb.opow o).mul_add_eq_of_lt', hb.opow_mul_eq_of_lt]
    · dsimp [linearCombination, lsum, Subfield.smul_def] at IH ⊢
      rw [sum_add_index' (by simp) (by simp [add_mul]), ← IH, sum_single_index (by simp), mul_comm]
      rfl
    · simp
    · apply cantorEval_lt
      · simp
      · simpa using hf
    · aesop (add safe apply [le_of_lt])

@[simp]
theorem ofFinsupp_single (x y) : ofFinsupp b hb (single x y) = y * ∗(b.val ^ x) := by
  simp [ofFinsupp_def, Subfield.smul_def]

@[simp]
theorem toFinsupp_opow_mul (o : Ordinal) {x : Nimber} (hx : x < b)
    : toFinsupp b hb (x * ∗(b.val ^ o)) = single o ⟨x, hx⟩ := by
  simp [← ofFinsupp_inj]

@[simp]
theorem toFinsupp_opow (o : Ordinal) : toFinsupp b hb (∗(b.val ^ o)) = single o 1 := by
  simpa using! toFinsupp_opow_mul b hb o hb.one_lt

@[simp]
theorem toFinsupp_one : toFinsupp b hb 1 = single 0 1 := by simpa using toFinsupp_opow b hb 0

/-- {name}`toFinsupp` as a {name}`LinearEquiv`. -/
@[expose]
def toFinsuppIso : Nimber ≃ₗ[hb.toSubfield] (Ordinal →₀ hb.toSubfield) :=
  .symm {
    toFun := ofFinsupp b hb
    invFun := toFinsupp b hb
    left_inv := toFinsupp_ofFinsupp b hb
    right_inv := ofFinsupp_toFinsupp b hb
    map_add' x y := by
      simp_rw [ofFinsupp_def]
      apply sum_add_index'
      · simp
      · simp [add_mul, Subfield.smul_def]
    map_smul' := by simp [ofFinsupp_def]
  }

@[simp]
theorem coe_toFinsuppIso : toFinsuppIso b hb = toFinsupp b hb := rfl

@[simp]
theorem coe_toFinsuppIso_symm : (toFinsuppIso b hb).symm = ofFinsupp b hb := rfl

@[simp]
theorem toFinsupp_add (x y) : toFinsupp b hb (x + y) = toFinsupp b hb x + toFinsupp b hb y :=
  (toFinsuppIso b hb).map_add x y

@[simp]
theorem ofFinsupp_add (x y) : ofFinsupp b hb (x + y) = ofFinsupp b hb x + ofFinsupp b hb y :=
  (toFinsuppIso b hb).symm.map_add x y

variable {b} in
/-- Ordinal powers of {name}`b` form a basis for {name}`Nimber`. -/
@[expose, simps]
def IsField.opowBasis : Module.Basis Ordinal.{u} hb.toSubfield Nimber where
  repr := toFinsuppIso b hb

@[simp]
theorem IsField.opowBasis_apply (e : Ordinal) : hb.opowBasis e = ∗(b.val ^ e) := by simp [opowBasis]

end Nimber
end

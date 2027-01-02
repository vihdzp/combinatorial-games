/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Surreal.HahnSeries.Ring

set_option doc.verso.suggestions true

/-!
# Characterization of omnific integers by Hahn series

We show that omnific integers are exactly those whose support is contained in the nonnegative
surreals, and whose zero coefficient is an integer.
-/

public noncomputable section

open Set

namespace Surreal
variable {x y : Surreal}

/-! ## Characterization -/

theorem IsOmnific.support_subset (h : IsOmnific x) : support x ⊆ Ici 0 := by
  simpa using support_subset_of_round_eq h

theorem IsOmnific.coeff_eq_zero_of_lt (h : IsOmnific x) (hy : y < 0) : x.coeff y = 0 := by
  rw [← notMem_support_iff]
  exact fun hyx ↦ (h.support_subset hyx).not_gt hy

theorem IsOmnific.of_support_subset_Ioi (hx : x.support ⊆ Ioi 0) : IsOmnific x := by
  apply round_eq_of_support_subset _ zero_lt_one
  simpa

@[simp]
theorem IsOmnific.trunc_zero (x : Surreal) : IsOmnific (x.trunc 0) := by
  apply IsOmnific.of_support_subset_Ioi
  simp

/-- The subring of omnific integers is truncation-closed. -/
theorem IsOmnific.trunc {x : Surreal} (hx : IsOmnific x) {i : Surreal} : IsOmnific (x.trunc i) := by
  obtain hi | hi := le_or_gt 0 i
  · apply IsOmnific.of_support_subset_Ioi
    grind
  · rwa [trunc_eq_self fun j hj ↦ hi.trans_le (hx.support_subset hj)]

theorem IsOmnific.trunc_add_coeff_eq (h : IsOmnific x) : x.trunc 0 + x.coeff 0 = x := by
  ext i
  rw [coeff_add, coeff_realCast]
  obtain hi | rfl | hi := lt_trichotomy i 0
  · rw [coeff_trunc_of_ge hi.le, Pi.single_eq_of_ne hi.ne, zero_add, h.coeff_eq_zero_of_lt hi]
  · rw [coeff_trunc_of_ge le_rfl, Pi.single_eq_same, zero_add]
  · rw [coeff_trunc_of_lt hi, Pi.single_eq_of_ne hi.ne', add_zero]

theorem IsOmnific.infPart_eq_zero (h : IsOmnific x) : infPart x = 0 := by
  rw [infPart, sub_sub, h.trunc_add_coeff_eq, sub_self]

theorem IsOmnific.coeff_zero_mem_range_intCast (h : IsOmnific x)
    : x.coeff 0 ∈ range ((↑) : ℤ → _) := by
  rwa [← isOmnific_realCast_iff, ← isOmnific_add_iff_right (.trunc_zero x), h.trunc_add_coeff_eq]

/-- The characterization of omnific integers in terms of their Hahn series coefficients. -/
theorem isOmnific_iff_subset_and_mem_range
    : IsOmnific x ↔ support x ⊆ Ici 0 ∧ x.coeff 0 ∈ range ((↑) : ℤ → _) where
  mp hx := ⟨hx.support_subset, hx.coeff_zero_mem_range_intCast⟩
  mpr := by
    intro ⟨hx, ⟨n, hn⟩⟩
    rw [← isOmnific_sub_iff_left (.intCast n), ← Real.toSurreal_intCast, hn]
    apply IsOmnific.of_support_subset_Ioi
    rw [← Ici_sdiff_left]
    apply subset_sdiff_singleton
    · apply support_sub_subset.trans (union_subset hx <| support_realCast_subset.trans _)
      simp
    · simp

@[simp]
theorem isOmnific_wpow_iff : IsOmnific (ω^ x) ↔ 0 ≤ x := by
  rw [isOmnific_iff_subset_and_mem_range]
  aesop

/-- The {lit}`ω`-map as an omnific integer. -/
def Omnific.wpow (x : Nonneg Surreal) : Omnific := .mk (ω^ x) (isOmnific_wpow_iff.2 x.val_nonneg)

@[simp]
theorem Omnific.coe_wpow (x : Nonneg Surreal) : wpow x = ω^ x.val := coe_mk ..

@[simp]
theorem Omnific.wpow_zero : wpow 0 = 1 := by ext; simp

@[simp]
theorem Omnific.wpow_pos (x : Nonneg Surreal) : 0 < wpow x := by
  rw [← zero_lt_coe, coe_wpow]
  exact Surreal.wpow_pos x

@[simp]
theorem Omnific.wpow_ne_zero (x : Nonneg Surreal) : wpow x ≠ 0 := (Omnific.wpow_pos x).ne'

/-! ## Floor and ceiling -/

open scoped Classical in
/--
`⌊x⌋ₛ` is the greatest omnific integer {given (type := "Omnific")}`n` such that {lean}`n ≤ x`.
-/
def floor (x : Surreal) : Omnific :=
  let n' := x.trunc 0 + ⌊x.coeff 0⌋
  let n := Omnific.mk n' <| (IsOmnific.trunc_zero x).add (.intCast _)
  if x < n' then n - 1 else n

@[inherit_doc]
notation "⌊" x "⌋ₛ" => Surreal.floor x

@[simp]
theorem trunc_floor_zero (x : Surreal) : trunc ⌊x⌋ₛ 0 = x.trunc 0 := by
  dsimp [floor]
  split_ifs <;> simp

theorem coeff_floor_of_pos (x : Surreal) {i : Surreal} (hi : 0 < i) : coeff ⌊x⌋ₛ i = coeff x i := by
  rw [← coeff_trunc_of_lt hi, trunc_floor_zero, coeff_trunc_of_lt hi]

theorem coeff_floor_zero_le (x : Surreal) : coeff ⌊x⌋ₛ 0 ≤ x.coeff 0 := by
  dsimp [floor]
  split_ifs with h
  · simpa using (Int.floor_le _).trans (lt_add_one _).le
  · simpa using Int.floor_le _

@[simp]
theorem floor_le (x : Surreal) : ⌊x⌋ₛ ≤ x := by
  dsimp [floor]
  split_ifs with h
  · apply le_of_lt
    rw [Omnific.coe_sub, Omnific.coe_mk, Omnific.coe_one, lt_iff_coeff]
    refine ⟨0, fun i hi ↦ ?_, ?_⟩
    · aesop
    · simpa using (sub_one_lt _).trans_le (Int.floor_le _)
  · simpa using h

@[simp]
theorem lt_floor_add_one (x : Surreal) : x < ⌊x⌋ₛ + 1 := by
  dsimp [floor]
  split_ifs with h
  · simpa
  · rw [not_lt] at h
    rw [Omnific.coe_mk]
    obtain h | h := h.eq_or_lt
    · conv_lhs => rw [← h]
      simp
    · obtain ⟨i, hix, hix'⟩ := lt_iff_coeff.1 h
      obtain hi | rfl | hi := lt_trichotomy 0 i
      · simp [hi, hi.ne'] at hix'
      · simp at hix'
        rw [add_assoc, ← sub_lt_iff_lt_add', ← sub_lt_sub_iff_right, ← infPart,
          ← Real.toSurreal_one, ← Real.toSurreal_intCast, ← Real.toSurreal_add,
          ← Real.toSurreal_sub]
        have H : 0 < (↑ ⌊x.coeff 0⌋ + 1 - x.coeff 0 : ℝ) := by simp
        apply ArchimedeanClass.lt_of_mk_lt_mk_of_nonneg
        · rw [Surreal.mk_realCast H.ne']
          exact archimedeanClassMk_infPart_pos _
        · rw [Real.toSurreal_nonneg_iff]
          exact H.le
      · rw [lt_iff_coeff]
        refine ⟨0, fun j hji ↦ ?_, ?_⟩
        · aesop
        · simp

theorem sub_one_lt_floor (x : Surreal) : x - 1 < ⌊x⌋ₛ := by
  rw [sub_lt_iff_lt_add]
  exact lt_floor_add_one x

theorem gc_coe_floor : GaloisConnection Omnific.coe floor := by
  intro n x
  obtain h | h := le_or_gt n ⌊x⌋ₛ
  · apply iff_of_true _ h
    grw [h, floor_le]
  · apply iff_of_false _ h.not_ge
    rw [← Order.add_one_le_iff, ← Omnific.coe_le_coe, Omnific.coe_add_one] at h
    exact ((lt_floor_add_one _).trans_le h).not_ge

@[simp]
theorem le_floor {n : Omnific} {x : Surreal} : n ≤ ⌊x⌋ₛ ↔ n ≤ x := gc_coe_floor.le_iff_le.symm

@[simp]
theorem floor_lt {n : Omnific} {x : Surreal} : ⌊x⌋ₛ < n ↔ x < n := gc_coe_floor.lt_iff_lt.symm

theorem floor_eq_iff {x : Surreal} {n : Omnific} : ⌊x⌋ₛ = n ↔ n ≤ x ∧ x < n + 1 := by
  constructor
  · rintro rfl
    exact ⟨floor_le x, lt_floor_add_one x⟩
  · intro ⟨hnx, hxn⟩
    apply le_antisymm
    · rwa [← Order.lt_add_one_iff, floor_lt, Omnific.coe_add_one]
    · rwa [le_floor]

@[simp]
theorem floor_coe (n : Omnific) : ⌊n⌋ₛ = n := by
  rw [← Omnific.coe_inj]
  apply (floor_le n).antisymm
  rw [Omnific.coe_le_coe, le_floor]

theorem floor_of_isOmnific {x : Surreal} (hx : IsOmnific x) : ⌊x⌋ₛ = .mk x hx := by
  simpa using floor_coe (.mk x hx)

@[simp]
theorem floor_eq_self_iff {x : Surreal} : ⌊x⌋ₛ = x ↔ IsOmnific x := by
  constructor <;> intro hx
  · rw [← hx]
    exact Omnific.prop _
  · rw [floor_of_isOmnific hx, Omnific.coe_mk]

@[simp]
theorem floor_coe_add (n : Omnific) (x : Surreal) : ⌊n + x⌋ₛ = n + ⌊x⌋ₛ := by
  rw [floor_eq_iff]
  constructor
  · simp
  · simp [add_assoc]

@[simp]
theorem floor_add_coe (n : Omnific) (x : Surreal) : ⌊x + n⌋ₛ = ⌊x⌋ₛ + n := by
  rw [add_comm, floor_coe_add, add_comm]

@[simp]
theorem floor_sub_coe (n : Omnific) (x : Surreal) : ⌊x - n⌋ₛ = ⌊x⌋ₛ - n := by
  rw [sub_eq_add_neg, ← Omnific.coe_neg, floor_add_coe, sub_eq_add_neg]

theorem floor_wpow_of_nonneg {x : Surreal} (hx : 0 ≤ x) : ⌊ω^ x⌋ₛ = .wpow ⟨x, hx⟩ :=
  floor_of_isOmnific (isOmnific_wpow_iff.2 hx)

theorem floor_wpow_of_neg {x : Surreal} (hx : x < 0) : ⌊ω^ x⌋ₛ = 0 := by
  rw [floor_eq_iff]
  constructor
  · simp
  · simpa [← wpow_zero]

@[simp]
theorem floor_realCast (r : ℝ) : ⌊r⌋ₛ = ⌊r⌋ := by
  dsimp [floor]
  split_ifs with h
  · contrapose! h
    simpa using mod_cast Int.floor_le r
  · ext
    simp

@[simp]
theorem floor_ratCast (q : ℚ) : ⌊q⌋ₛ = ⌊q⌋ := mod_cast floor_realCast q
@[simp]
theorem floor_intCast (n : ℤ) : ⌊n⌋ₛ = n := by simpa using floor_coe n
@[simp]
theorem floor_natCast (n : ℕ) : ⌊n⌋ₛ = n := by simpa using floor_coe n
@[simp]
theorem floor_zero : ⌊0⌋ₛ = 0 := by simpa using floor_coe 0
@[simp]
theorem floor_one : ⌊1⌋ₛ = 1 := by simpa using floor_coe 1

/--
`⌈x⌉ₛ` is the smallest omnific integer {given (type := "Omnific")}`n` such that {lean}`x ≤ n`.
-/
def ceil (x : Surreal) : Omnific := - ⌊-x⌋ₛ

@[inherit_doc]
notation "⌈" x "⌉ₛ" => Surreal.ceil x

@[simp]
theorem ceil_neg (x : Surreal) : ⌈-x⌉ₛ = - ⌊x⌋ₛ := by simp [ceil]
@[simp]
theorem floor_neg (x : Surreal) : ⌊-x⌋ₛ = - ⌈x⌉ₛ := by simp [ceil]

@[simp]
theorem trunc_ceil_zero (x : Surreal) : trunc ⌈x⌉ₛ 0 = x.trunc 0 := by
  rw [ceil, Omnific.coe_neg, trunc_neg, trunc_floor_zero, trunc_neg, neg_neg]

theorem coeff_ceil_of_pos (x : Surreal) {i : Surreal} (hi : 0 < i) : coeff ⌈x⌉ₛ i = coeff x i := by
  rw [ceil, Omnific.coe_neg, coeff_neg, coeff_floor_of_pos _ hi, coeff_neg, neg_neg]

theorem le_coeff_ceil_zero (x : Surreal) : x.coeff 0 ≤ coeff ⌈x⌉ₛ 0 := by
  rw [ceil, Omnific.coe_neg, coeff_neg, le_neg, ← coeff_neg]
  exact coeff_floor_zero_le _

@[simp]
theorem le_ceil (x : Surreal) : x ≤ ⌈x⌉ₛ := by
  rw [ceil, Omnific.coe_neg, le_neg]
  exact floor_le _

@[simp]
theorem ceil_sub_one_lt (x : Surreal) : ⌈x⌉ₛ - 1 < x := by
  rw [ceil, Omnific.coe_neg, ← neg_add', neg_lt]
  exact lt_floor_add_one _

theorem ceil_lt_add_one (x : Surreal) : ⌈x⌉ₛ < x + 1 := by
  rw [← sub_lt_iff_lt_add]
  exact ceil_sub_one_lt x

theorem gc_ceil_coe : GaloisConnection ceil Omnific.coe := by
  intro n x
  rw [ceil, neg_le, le_floor, Omnific.coe_neg, neg_le_neg_iff]

@[simp]
theorem ceil_le {n : Omnific} {x : Surreal} : ⌈x⌉ₛ ≤ n ↔ x ≤ n := gc_ceil_coe.le_iff_le

@[simp]
theorem lt_ceil {n : Omnific} {x : Surreal} : n < ⌈x⌉ₛ ↔ n < x := gc_ceil_coe.lt_iff_lt

theorem ceil_eq_iff {x : Surreal} {n : Omnific} : ⌈x⌉ₛ = n ↔ n - 1 < x ∧ x ≤ n := by
  constructor
  · rintro rfl
    exact ⟨ceil_sub_one_lt x, le_ceil x⟩
  · intro ⟨hnx, hxn⟩
    apply le_antisymm
    · rwa [ceil_le]
    · rwa [← Order.sub_one_lt_iff, lt_ceil, Omnific.coe_sub_one]

@[simp]
theorem ceil_coe (n : Omnific) : ⌈n⌉ₛ = n := by simpa using floor_coe (-n)

theorem ceil_of_isOmnific {x : Surreal} (hx : IsOmnific x) : ⌈x⌉ₛ = .mk x hx := by
  simpa using ceil_coe (.mk x hx)

@[simp]
theorem ceil_eq_self_iff {x : Surreal} : ⌈x⌉ₛ = x ↔ IsOmnific x := by
  constructor <;> intro hx
  · rw [← hx]
    exact Omnific.prop _
  · rw [ceil_of_isOmnific hx, Omnific.coe_mk]

@[simp]
theorem ceil_coe_add (n : Omnific) (x : Surreal) : ⌈n + x⌉ₛ = n + ⌈x⌉ₛ := by
  rw [ceil_eq_iff]
  constructor
  · simp [add_sub_assoc]
  · simp

@[simp]
theorem ceil_add_coe (n : Omnific) (x : Surreal) : ⌈x + n⌉ₛ = ⌈x⌉ₛ + n := by
  rw [add_comm, ceil_coe_add, add_comm]

@[simp]
theorem ceil_sub_coe (n : Omnific) (x : Surreal) : ⌈x - n⌉ₛ = ⌈x⌉ₛ - n := by
  rw [sub_eq_add_neg, ← Omnific.coe_neg, ceil_add_coe, sub_eq_add_neg]

theorem ceil_wpow_of_nonneg {x : Surreal} (hx : 0 ≤ x) : ⌈ω^ x⌉ₛ = .wpow ⟨x, hx⟩ :=
  ceil_of_isOmnific (isOmnific_wpow_iff.2 hx)

theorem ceil_wpow_of_neg {x : Surreal} (hx : x ≤ 0) : ⌈ω^ x⌉ₛ = 1 := by
  rw [ceil_eq_iff]
  constructor
  · simp
  · simpa [← wpow_zero]

@[simp]
theorem ceil_realCast (r : ℝ) : ⌈r⌉ₛ = ⌈r⌉ := by simpa [Int.floor_neg] using floor_realCast (-r)

@[simp]
theorem ceil_ratCast (q : ℚ) : ⌈q⌉ₛ = ⌈q⌉ := mod_cast ceil_realCast q
@[simp]
theorem ceil_intCast (n : ℤ) : ⌈n⌉ₛ = n := by simpa using ceil_coe n
@[simp]
theorem ceil_natCast (n : ℕ) : ⌈n⌉ₛ = n := by simpa using ceil_coe n
@[simp]
theorem ceil_zero : ⌈0⌉ₛ = 0 := by simpa using ceil_coe 0
@[simp]
theorem ceil_one : ⌈1⌉ₛ = 1 := by simpa using ceil_coe 1

theorem IsOmnific.round_one (x : Surreal) : IsOmnific (x.round 1) := by
  by_contra hx
  obtain h | h | h := lt_trichotomy x (x.round 1)
  · refine (x.birthday_round_lt ⟨(sub_one_lt x).trans_le (le_ceil x), ?_⟩ ?_).not_ge
      (⌈x⌉ₛ.prop.birthday_le_of_mem_Ioo ⟨(ceil_sub_one_lt x).trans h, ?_⟩)
    · rw [← sub_lt_iff_lt_add]
      exact ceil_sub_one_lt x
    · contrapose hx
      rw [hx]
      exact Omnific.prop _
    · apply (round_lt_add zero_lt_one).trans_le
      simp
  · apply hx
    rwa [← h, IsOmnific, eq_comm]
  · refine (x.birthday_round_lt ⟨?_, (floor_le x).trans_lt (lt_add_one x)⟩ ?_).not_ge
      (⌊x⌋ₛ.prop.birthday_le_of_mem_Ioo ⟨?_, h.trans (lt_floor_add_one x)⟩)
    · rw [sub_lt_iff_lt_add]
      exact lt_floor_add_one x
    · contrapose hx
      rw [hx]
      exact Omnific.prop _
    · apply (sub_lt_round zero_lt_one).trans_le'
      simp

/-! ## Residue map -/

/-- Auxiliary declaration for `Omnific.residue`. -/
private def residueFun (x : Omnific) : ℤ := x.prop.coeff_zero_mem_range_intCast.choose

private theorem intCast_residueFun (x : Omnific) : residueFun x = x.coe.coeff 0 :=
  Classical.choose_spec x.prop.coeff_zero_mem_range_intCast

theorem IsOmnific.coeff_mul_zero {x y : Surreal} (hx : IsOmnific x) (hy : IsOmnific y)
    : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  conv_lhs => rw [← zero_add 0]
  exact coeff_mul_add_of_support_subset_Ici hx.support_subset hy.support_subset

/-- The function which returns the real part of an omnific integer. -/
def Omnific.residue : Omnific →+* ℤ where
  toFun := residueFun
  map_zero' := by rw [← Int.cast_inj (α := ℝ)]; simp [intCast_residueFun]
  map_one' := by rw [← Int.cast_inj (α := ℝ)]; simp [intCast_residueFun]
  map_add' x y := by rw [← Int.cast_inj (α := ℝ)]; simp [intCast_residueFun]
  map_mul' x y := by
    rw [← Int.cast_inj (α := ℝ), Int.cast_mul]
    simp_rw [intCast_residueFun, Omnific.coe_mul]
    exact IsOmnific.coeff_mul_zero x.prop y.prop

@[simp]
theorem Omnific.intCast_residue (x : Omnific) : (x.residue : ℝ) = x.coe.coeff 0 :=
  intCast_residueFun _

theorem Omnific.residue_eq_zero_iff {x : Omnific} : x.residue = 0 ↔ x.coe.coeff 0 = 0 := by
  rw [← Int.cast_inj (α := ℝ), intCast_residue, Int.cast_zero]

theorem Omnific.residue_wpow {x : Surreal} (hx : 0 < x) : residue (wpow ⟨x, hx.le⟩) = 0 := by
  rw [residue_eq_zero_iff, coe_wpow, Nonneg.val_mk, coeff_wpow, Pi.single_eq_of_ne hx.ne]

@[simp]
theorem Omnific.residue_wpow_one : residue (wpow 1) = 0 := Omnific.residue_wpow zero_lt_one

theorem Omnific.ker_residue_ne_bot : residue.ker ≠ ⊥ := by
  intro h
  rw [Submodule.eq_bot_iff] at h
  simpa using h (wpow 1)

/-- Any non-zero principal ideal has a least positive element. -/
theorem Omnific.exists_minimal_of_isPrincipal {s : Ideal Omnific} (hs : s ≠ ⊥) (hs' : s.IsPrincipal)
    : ∃ a, IsLeast ((s : Set Omnific) ∩ Ioi 0) a := by
  obtain ⟨a, rfl⟩ := hs'
  obtain ha | rfl | ha := lt_trichotomy 0 a
  · refine ⟨a, ⟨by simp, ha⟩, fun b ⟨hb, hb'⟩ ↦ ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hb
    obtain ⟨b, rfl⟩ := hb
    replace hb' := pos_of_mul_pos_left hb' ha.le
    rw [← Order.one_le_iff_pos] at hb'
    exact le_mul_of_one_le_left ha.le hb'
  · simp at hs
  · refine ⟨-a, ⟨by simp, by simpa⟩, fun b ⟨hb, hb'⟩ ↦ ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hb
    obtain ⟨b, rfl⟩ := hb
    replace hb' := neg_of_mul_pos_left hb' ha.le
    rw [← neg_pos, ← Order.one_le_iff_pos, ← le_neg] at hb'
    rw [← neg_one_mul]
    exact mul_le_mul_of_nonpos_right hb' ha.le

/--
The kernel of {name}`Omnific.residue` is an explicit counterexample for omnific integers being a
principal ideal domain.
-/
theorem Omnific.not_isIntegral_ker_residue : ¬residue.ker.IsPrincipal := by
  intro h
  obtain ⟨a, ⟨⟨ha, ha₀ : 0 < a⟩, ha'⟩⟩ := exists_minimal_of_isPrincipal ker_residue_ne_bot h
  rw [SetLike.mem_coe, RingHom.mem_ker, residue_eq_zero_iff] at ha
  refine (@ha' (mk (a * (2⁻¹ : ℝ)) (.of_support_subset_Ioi ?_)) ⟨?_, ?_⟩).not_gt ?_
  · grw [support_mul_subset, support_realCast_subset]
    simp_rw [add_singleton, add_zero, image_id']
    intro x hx
    rw [Set.mem_Ioi]
    apply (a.prop.support_subset hx).lt_of_ne
    rintro rfl
    contradiction
  · rw [SetLike.mem_coe, RingHom.mem_ker, residue_eq_zero_iff, coe_mk, coeff_mul_realCast, ha,
      zero_mul]
  · simpa [← zero_lt_coe] using ha₀
  · rw [← coe_lt_coe, coe_mk]
    simp [ha₀, two_inv_lt_one]

end Surreal
end

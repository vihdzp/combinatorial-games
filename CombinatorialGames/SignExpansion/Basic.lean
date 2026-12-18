/-
Copyright (c) 2025 Aaron Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Liu, Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Game.Player
public import CombinatorialGames.Mathlib.SignType
public import CombinatorialGames.NatOrdinal.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.CompleteLattice.PiLex

import Mathlib.Order.ConditionallyCompleteLattice.WithTop

/-!
# Sign expansions

In this repository we define the type of `Surreal` numbers following Conway's theory of games. A
popular alternative is to instead define the surreals as potentially infinite "expansions of signs",
setting for instance `+ = 1`, `- = -1`, `+- = ½`, etc.

This file defines the type `SignExpansion` and constructs its basic instances. We do not yet link it
to the development of surreal numbers.
-/

universe u

@[expose] public section

/-! ## For Mathlib -/

attribute [grind =] Pi.toLex_apply

instance : ZeroLEOneClass SignType where
  zero_le_one := by decide

open Pointwise in
@[local simp ←]
theorem Set.preimage_neg {α ι : Type*} [InvolutiveNeg α] (f : ι → α) {s : Set α} :
    f ⁻¹' (-s) = (-f) ⁻¹' s :=
  rfl

@[simp]
theorem Pi.Lex.neg_apply {α β : Type*} [Neg β] (x : Lex (α → β)) (i : α) : (-x) i = -x i :=
  rfl

protected theorem SignType.neg_lt {x y : SignType} : -x < y ↔ -y < x := by
  decide +revert

protected theorem SignType.lt_neg {x y : SignType} : x < -y ↔ y < -x := by
  decide +revert

-- TODO: we're missing an `AntitoneNeg` typeclass to express the following theorems generally.

theorem Pi.Lex.neg_lt_neg {α : Type*} [LinearOrder α] {x y : Lex (α → SignType)} (h : x < y) :
    -y < -x := by
  obtain ⟨i, hi⟩ := h
  use i
  simp_all

@[simp]
theorem Pi.Lex.neg_lt_neg_iff {α : Type*} [LinearOrder α] {x y : Lex (α → SignType)} :
    -x < -y ↔ y < x where
  mp := by simpa using @Pi.Lex.neg_lt_neg _ _ (-x) (-y)
  mpr := Pi.Lex.neg_lt_neg

theorem Pi.Lex.neg_le_neg {α : Type*} [LinearOrder α] {x y : Lex (α → SignType)} (h : x ≤ y) :
    -y ≤ -x :=
  map_le_of_gt_imp_le_of_ge (fun h' ↦ (Pi.Lex.neg_lt_neg h').le) h

@[simp]
theorem Pi.Lex.neg_le_neg_iff {α : Type*} [LinearOrder α] {x y : Lex (α → SignType)} :
    -x ≤ -y ↔ y ≤ x where
  mp := by simpa using @Pi.Lex.neg_le_neg _ _ (-x) (-y)
  mpr := Pi.Lex.neg_le_neg

theorem Pi.Lex.neg_lt_iff {α : Type*} [LinearOrder α] {x y : Lex (α → SignType)} :
    -x < y ↔ -y < x := by
  simpa using Pi.Lex.neg_lt_neg_iff (y := -y)

theorem Pi.Lex.lt_neg_iff {α : Type*} [LinearOrder α] {x y : Lex (α → SignType)} :
    x < -y ↔ y < -x := by
  simpa using Pi.Lex.neg_lt_neg_iff (x := -x)

theorem Pi.Lex.neg_le_iff {α : Type*} [LinearOrder α] {x y : Lex (α → SignType)} :
    -x ≤ y ↔ -y ≤ x := by
  simpa using Pi.Lex.neg_le_neg_iff (y := -y)

theorem Pi.Lex.le_neg_iff {α : Type*} [LinearOrder α] {x y : Lex (α → SignType)} :
    x ≤ -y ↔ y ≤ -x := by
  simpa using Pi.Lex.neg_le_neg_iff (x := -x)

/-! ## Sign expansions -/

noncomputable section

/-- A sign expansion is a an ordinal indexed sequence of `1`s and `-1`s, followed by `0`s. -/
structure SignExpansion : Type (u + 1) where
  /-- The sequence defining the sign expansion. -/
  sign : NatOrdinal.{u} → SignType
  /-- Every sign after the first `0` is also `0`.

  Do not use directly, use `isUpperSet_preimage_singleton_zero` instead. -/
  isUpperSet_preimage_singleton_zero' : IsUpperSet (sign ⁻¹' {0})

namespace SignExpansion
open Order

instance : FunLike SignExpansion NatOrdinal SignType where
  coe := sign
  coe_injective a b hab := by cases a; cases b; cases hab; rfl

/-- Every sign after the first `0` is also `0`. -/
theorem isUpperSet_preimage_singleton_zero (x : SignExpansion) : IsUpperSet (x ⁻¹' {0}) :=
  x.isUpperSet_preimage_singleton_zero'

/-- Adjust definitional equalities of a sign expansion. -/
def copy (x : SignExpansion) (sign : NatOrdinal → SignType)
    (h : sign = x) : SignExpansion where
  sign
  isUpperSet_preimage_singleton_zero' := h ▸ isUpperSet_preimage_singleton_zero x

@[simp]
theorem copy_eq (x : SignExpansion) (sign : NatOrdinal → SignType)
    (h : sign = x) : x.copy sign h = x :=
  DFunLike.coe_injective h

@[simp] theorem coe_mk (f h) : mk f h = f := rfl
@[simp] theorem sign_eq_coe (x : SignExpansion) : x.sign = ⇑x := rfl

@[ext]
protected theorem ext {x y : SignExpansion} (hxy : ∀ o, x o = y o) : x = y :=
  DFunLike.coe_injective (funext hxy)

theorem mk_eq_mk {f g h₁ h₂} : mk f h₁ = mk g h₂ ↔ f = g := by
  simp

theorem apply_eq_zero_of_le {x : SignExpansion} {o o' : NatOrdinal}
    (hoo' : o ≤ o') (ho : x o = 0) : x o' = 0 :=
  isUpperSet_preimage_singleton_zero x hoo' ho

/-- The length of a sign expansion is the smallest ordinal at which it equals zero,
or `⊤` is no such ordinal exists. -/
@[no_expose]
def length (x : SignExpansion) : WithTop NatOrdinal :=
  sInf ((↑) '' (x ⁻¹' {0}))

theorem apply_of_length_le {x : SignExpansion} {o : NatOrdinal} (h : x.length ≤ o) : x o = 0 := by
  obtain he | he := (WithTop.some '' (x ⁻¹' {0})).eq_empty_or_nonempty
  · simp_all [length]
  · obtain ⟨a, ha, ha'⟩ := csInf_mem he
    apply apply_eq_zero_of_le _ ha
    rwa [← WithTop.coe_le_coe, ha']

theorem apply_eq_zero {x : SignExpansion} {o : NatOrdinal} : x o = 0 ↔ x.length ≤ o := by
  refine ⟨fun h ↦ csInf_le' ?_, apply_of_length_le⟩
  simpa

theorem apply_ne_zero {x : SignExpansion} {o : NatOrdinal} : x o ≠ 0 ↔ o < x.length := by
  simpa using apply_eq_zero.not

theorem length_eq_top {x : SignExpansion} : x.length = ⊤ ↔ ∀ o, x o ≠ 0 := by
  simpa [apply_eq_zero] using WithTop.eq_top_iff_forall_gt

/-! ## Basic sign expansions -/

/-- The constant sign expansion `sss...` -/
def const (s : SignType) : SignExpansion where
  sign _ := s
  isUpperSet_preimage_singleton_zero' := by aesop

@[simp] theorem coe_const (s : SignType) : ⇑(const s) = Function.const _ s := rfl
@[simp] theorem const_apply (s : SignType) (x : Ordinal) : const s x = s := rfl

instance : Zero SignExpansion where
  zero := const 0

instance : Inhabited SignExpansion where
  default := 0

@[simp] theorem coe_zero : ⇑(0 : SignExpansion) = 0 := rfl
theorem zero_apply (o : NatOrdinal) : (0 : SignExpansion) o = 0 := rfl

@[simp]
theorem length_zero : length 0 = 0 := by
  apply csInf_eq_bot_of_bot_mem; simp

@[simp]
theorem length_eq_zero_iff {x : SignExpansion} : length x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · ext o
    apply apply_of_length_le
    rw [hx]
    exact zero_le
  · rintro rfl
    exact length_zero

@[simp]
theorem apply_zero_eq_zero_iff {x : SignExpansion} : x 0 = 0 ↔ x = 0 := by
  cases s : x 0 with
  | zero =>
    apply iff_of_true rfl
    rwa [← length_eq_zero_iff, ← nonpos_iff_eq_zero, ← WithTop.coe_zero, ← apply_eq_zero]
  | one =>
    apply iff_of_false one_ne_zero
    rintro rfl
    simp at s
  | neg_one =>
    apply iff_of_false (by simp)
    rintro rfl
    simp at s

instance : Bot SignExpansion where
  bot := const (-1)

@[simp] theorem coe_bot : ⇑(⊥ : SignExpansion) = -1 := rfl
theorem bot_apply (o : NatOrdinal) : (⊥ : SignExpansion) o = -1 := rfl

@[simp]
theorem length_bot : length ⊥ = ⊤ := by
  simp [length]

instance : Top SignExpansion where
  top := const 1

@[simp] theorem coe_top : ⇑(⊤ : SignExpansion) = 1 := rfl
theorem top_apply (o : NatOrdinal) : (⊤ : SignExpansion) o = 1 := rfl

@[simp]
theorem length_top : length ⊤ = ⊤ := by
  simp [length]

theorem const_injective : Function.Injective const := by
  intro x y h
  rw [← const_apply x 0, ← const_apply y 0, h]

@[simp]
theorem const_inj {x y : SignType} : const x = const y ↔ x = y :=
  const_injective.eq_iff

@[simp] theorem bot_ne_zero : (⊥ : SignExpansion) ≠ 0 := const_injective.ne (by decide)
@[simp] theorem zero_ne_bot : 0 ≠ (⊥ : SignExpansion) := const_injective.ne (by decide)
@[simp] theorem top_ne_zero : (⊤ : SignExpansion) ≠ 0 := const_injective.ne (by decide)
@[simp] theorem zero_ne_top : 0 ≠ (⊤ : SignExpansion) := const_injective.ne (by decide)

/-- We say a sign expansion is "small" when it has length < ⊤. Equivalently, it contains at least
one (and thus infinitely many) zeros. -/
@[mk_iff small_iff_length_ne_top']
protected class Small (x : SignExpansion) : Prop where
  length_ne_top (x) : x.length ≠ ⊤

/-- The length of a small sign expansion, as a `NatOrdinal`. -/
abbrev Small.length (x : SignExpansion) [x.Small] : NatOrdinal :=
  x.length.untop (Small.length_ne_top x)

theorem Small.coe_length (x : SignExpansion) [x.Small] : Small.length x = x.length := by simp

@[simp]
theorem Small.apply_length (x : SignExpansion) [x.Small] : x (Small.length x) = 0 := by
  rw [apply_eq_zero, coe_length]

theorem Small.of_length_le_coe {x : SignExpansion} {o : NatOrdinal} (ho : x.length ≤ o) :
    x.Small where
  length_ne_top := by
    rw [← lt_top_iff_ne_top]
    grw [ho]
    exact WithTop.coe_lt_top o

theorem Small.length_eq {x : SignExpansion} {o : NatOrdinal} (ho : x.length = o) :
    haveI := Small.of_length_le_coe ho.le
    Small.length x = o := by
  rw! [Small.length, ho, WithTop.untop_coe]
  rfl

theorem Small.of_length_le {x y : SignExpansion} [y.Small] (h : x.length ≤ y.length) :
    x.Small where
  length_ne_top := by
    grw [h]
    exact Small.length_ne_top y

theorem small_iff_length_ne_top {x : SignExpansion} : x.Small ↔ x.length ≠ ⊤ :=
  small_iff_length_ne_top' x
theorem small_iff_length_lt_top {x : SignExpansion} : x.Small ↔ x.length < ⊤ :=
  small_iff_length_ne_top.trans lt_top_iff_ne_top.symm

alias ⟨Small.length_lt_top, _⟩ := small_iff_length_lt_top

@[simp] instance Small.zero : SignExpansion.Small 0 := ⟨by simp⟩

theorem small_iff_exists_eq_zero {x : SignExpansion} : x.Small ↔ ∃ o, x o = 0 := by
  rw [small_iff_length_ne_top, ne_eq, length_eq_top, not_forall_not]

instance : Neg SignExpansion where
  neg e := ⟨-e, by simpa using e.isUpperSet_preimage_singleton_zero⟩

@[simp] theorem coe_neg (x : SignExpansion) : ⇑(-x : SignExpansion) = -⇑x := rfl
theorem neg_apply (x : SignExpansion) (o : NatOrdinal) : (-x) o = -x o := rfl
@[simp] theorem neg_mk (f h) : -mk f h = mk (-f) (by simpa) := rfl

@[simp] theorem neg_zero : -(0 : SignExpansion) = 0 := rfl
@[simp] theorem neg_bot : -(⊥ : SignExpansion) = ⊤ := rfl
@[simp] theorem neg_top : -(⊤ : SignExpansion) = ⊥ := rfl

@[simp] theorem length_neg (x : SignExpansion) : length (-x) = length x := by simp [length]
@[simp] theorem small_neg_iff {x : SignExpansion} : (-x).Small ↔ x.Small := by
  simp [small_iff_length_ne_top]

instance Small.neg (x : SignExpansion) [x.Small] : (-x).Small := by
  rwa [small_neg_iff]

@[simp]
theorem Small.length_neg (x : SignExpansion) [x.Small] : Small.length (-x) = Small.length x := by
  rw [← WithTop.coe_inj, Small.coe_length, Small.coe_length, x.length_neg]

instance : InvolutiveNeg SignExpansion where
  neg_neg x := by ext; simp

@[simp] theorem neg_eq_zero {x : SignExpansion} : -x = 0 ↔ x = 0 := by
  rw [← neg_inj, neg_neg, neg_zero]
@[simp] theorem zero_eq_neg {x : SignExpansion} : 0 = -x ↔ 0 = x := by
  rw [← neg_inj, neg_neg, neg_zero]

@[simp]
theorem neg_eq_self_iff {x : SignExpansion} : -x = x ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · simpa using congrArg (fun x ↦ x 0) hx
  · rintro rfl
    rw [neg_zero]

@[simp]
theorem self_eq_neg_iff {x : SignExpansion} : x = -x ↔ x = 0 := by
  rw [eq_comm, neg_eq_self_iff]

/-- Cut off the part of a sign expansion after an ordinal `o`, by filling it in with zeros. -/
def trunc (x : SignExpansion) (o : WithTop NatOrdinal) : SignExpansion where
  sign i := if i < o then x i else 0
  isUpperSet_preimage_singleton_zero' := by
    intro a b hab ha
    rw [← WithTop.coe_le_coe] at hab
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ite_eq_right_iff, apply_eq_zero] at ha ⊢
    exact fun hb ↦ (ha (hab.trans_lt hb)).trans hab

@[inherit_doc] scoped notation x:70 " ↾ " o:70 => trunc x o
recommended_spelling "trunc" for "↾" in [«term_↾_»]

@[aesop simp]
theorem coe_trunc (x : SignExpansion) (o : WithTop NatOrdinal) :
    ⇑(x ↾ o) = fun i : NatOrdinal ↦ if i < o then x i else 0 :=
  rfl

@[simp]
theorem trunc_neg (x : SignExpansion) (o : WithTop NatOrdinal) : (-x) ↾ o = -x ↾ o := by
  aesop

theorem trunc_apply_of_coe_lt {x : SignExpansion} {o₁ : WithTop NatOrdinal}
    {o₂ : NatOrdinal} (h : o₂ < o₁) : (x ↾ o₁) o₂ = x o₂ := ite_eq_left h

theorem trunc_apply_of_le_coe {x : SignExpansion} {o₁ : WithTop NatOrdinal}
    {o₂ : NatOrdinal} (h : o₁ ≤ o₂) : (x ↾ o₁) o₂ = 0 := ite_eq_right h.not_gt

@[simp]
theorem length_trunc (x : SignExpansion) (o : WithTop NatOrdinal) :
    (x ↾ o).length = min x.length o := by
  refine eq_of_forall_ge_iff fun c ↦ ?_
  cases c <;> simp [← apply_eq_zero, trunc, imp_iff_or_not]

@[simp]
theorem small_trunc_coe (x : SignExpansion) (o : NatOrdinal) : (x ↾ o).Small := by
  rw [small_iff_length_ne_top, length_trunc]
  exact (min_lt_of_right_lt <| WithTop.coe_lt_top o).ne

instance small_trunc (x : SignExpansion.{u}) [x.Small] (o : WithTop NatOrdinal) : (x ↾ o).Small :=
  Small.of_length_le_coe (o := Small.length x) (by simp)

@[simp]
theorem Small.length_trunc (x : SignExpansion) [x.Small] (o : NatOrdinal) :
    Small.length (x ↾ o) = min (Small.length x) o := by
  simp [← WithTop.coe_inj]

@[simp]
theorem trunc_eq_self {x : SignExpansion} {o : WithTop NatOrdinal} : x ↾ o = x ↔ x.length ≤ o := by
  constructor <;> intro ho
  · rw [← ho, length_trunc]
    exact min_le_right ..
  · ext o'
    obtain ho' | ho' := lt_or_ge (↑o') x.length
    · exact trunc_apply_of_coe_lt (ho'.trans_le ho)
    · rw [apply_of_length_le ho']
      apply apply_of_length_le
      simp [ho']

@[simp] alias ⟨_, trunc_of_length_le⟩ := trunc_eq_self

@[simp, grind =]
theorem trunc_trunc_eq {x : SignExpansion} {o₁ o₂ : WithTop NatOrdinal} :
    (x ↾ o₁) ↾ o₂ = x ↾ min o₁ o₂ := by
  aesop

theorem trunc_zero_left (o : WithTop NatOrdinal) : 0 ↾ o = 0 := by
  simp

@[simp]
theorem trunc_zero_right (x : SignExpansion) : x ↾ 0 = 0 := by
  ext; simp [apply_eq_zero]

theorem trunc_top_right {x : SignExpansion} : x ↾ ⊤ = x := by
  simp

instance Small.small_range_trunc (x : SignExpansion.{u}) [x.Small] :
    Small.{u} (Set.range x.trunc) := by
  apply small_of_surjective (f := fun o : Set.Iic (Small.length x) ↦ ⟨_, o, rfl⟩)
  rintro ⟨_, o, rfl⟩
  obtain ho | ho := lt_or_ge o (Small.length x)
  · cases o with
    | top => simp at ho
    | coe o => exact ⟨⟨o, mod_cast ho.le⟩, rfl⟩
  · refine ⟨⟨Small.length x, by simp⟩, Subtype.ext ?_⟩
    simp_rw [WithTop.coe_untop, trunc_of_length_le le_rfl]
    rw [eq_comm, trunc_eq_self]
    simpa using ho

/-! ## Order structure -/

-- This has deliberately not been upstreamed to Mathlib.
instance : CompleteLinearOrder SignType := Fintype.toCompleteLinearOrder _

instance : LinearOrder SignExpansion :=
  LinearOrder.lift' (toLex ⇑·) (by simp [Function.Injective])

theorem le_iff_toLex {x y : SignExpansion} : x ≤ y ↔ toLex ⇑x ≤ toLex ⇑y := .rfl
theorem lt_iff_toLex {x y : SignExpansion} : x < y ↔ toLex ⇑x < toLex ⇑y := .rfl

instance : BoundedOrder SignExpansion where
  le_top _ := le_iff_toLex.2 le_top
  bot_le _ := le_iff_toLex.2 bot_le

protected theorem neg_lt_neg {x y : SignExpansion} (h : x < y) : -y < -x :=
  Pi.Lex.neg_lt_neg h

@[simp]
protected theorem neg_lt_neg_iff {x y : SignExpansion} : -x < -y ↔ y < x :=
  Pi.Lex.neg_lt_neg_iff

@[simp]
protected theorem neg_le_neg_iff {x y : SignExpansion} : -x ≤ -y ↔ y ≤ x :=
  Pi.Lex.neg_le_neg_iff

@[simp]
protected theorem neg_covBy_neg_iff {x y : SignExpansion} : -x ⋖ -y ↔ y ⋖ x := by
  rw [covBy_iff_le_iff_lt_left, covBy_iff_le_iff_lt_right, (Equiv.neg _).forall_congr_left]
  simp

protected theorem neg_le {x y : SignExpansion} : -x ≤ y ↔ -y ≤ x := by
  simpa using SignExpansion.neg_le_neg_iff (y := -y)

protected theorem le_neg {x y : SignExpansion} : x ≤ -y ↔ y ≤ -x := by
  simpa using SignExpansion.neg_le_neg_iff (x := -x)

protected theorem neg_lt {x y : SignExpansion} : -x < y ↔ -y < x := by
  simpa using SignExpansion.neg_lt_neg_iff (y := -y)

protected theorem lt_neg {x y : SignExpansion} : x < -y ↔ y < -x := by
  simpa using SignExpansion.neg_lt_neg_iff (x := -x)

protected theorem neg_covBy {x y : SignExpansion} : -x ⋖ y ↔ -y ⋖ x := by
  simpa using SignExpansion.neg_covBy_neg_iff (y := -y)

protected theorem covBy_neg {x y : SignExpansion} : x ⋖ -y ↔ y ⋖ -x := by
  simpa using SignExpansion.neg_covBy_neg_iff (x := -x)

@[simp] theorem neg_le_zero {x : SignExpansion} : -x ≤ 0 ↔ 0 ≤ x := by
  simpa using @SignExpansion.neg_le x 0
@[simp] theorem zero_le_neg {x : SignExpansion} : 0 ≤ -x ↔ x ≤ 0 := by
  simpa using @SignExpansion.le_neg 0 x
@[simp] theorem neg_lt_zero {x : SignExpansion} : -x < 0 ↔ 0 < x := by
  simpa using @SignExpansion.neg_lt x 0
@[simp] theorem zero_lt_neg {x : SignExpansion} : 0 < -x ↔ x < 0 := by
  simpa using @SignExpansion.lt_neg 0 x

theorem cmp_trunc (x : SignExpansion) (o : NatOrdinal) : cmp x (x ↾ o) = (x o).orderingEquiv := by
  cases ho : x o
  · rwa [SignType.orderingEquiv_zero, cmp_eq_eq_iff, eq_comm, trunc_eq_self, ← apply_eq_zero]
  · rw [SignType.orderingEquiv_neg_one, cmp_eq_lt_iff]
    use o
    aesop
  · rw [SignType.orderingEquiv_one, cmp_eq_gt_iff]
    use o
    aesop

@[simp]
theorem lt_trunc_iff {x : SignExpansion} {o : NatOrdinal} : x < x ↾ o ↔ x o = -1 := by
  rw [← cmp_eq_lt_iff, cmp_trunc, SignType.orderingEquiv_eq_lt_iff]

@[simp]
theorem trunc_lt_iff {x : SignExpansion} {o : NatOrdinal} : x ↾ o < x ↔ x o = 1 := by
  rw [← cmp_eq_gt_iff, cmp_trunc, SignType.orderingEquiv_eq_gt_iff]

theorem eq_of_length_le_of_forall_lt_iff {x y : SignExpansion} (hxy : y.length ≤ x.length)
    (hlt : ∀ z, z.length < x.length → ∀ p : Player, p.LT z y ↔ p.LT z x) : x = y := by
  ext o
  induction o using WellFoundedLT.induction with | ind o IH
  obtain hxo | hox := le_or_gt x.length o
  · rw [apply_eq_zero.2 hxo, apply_eq_zero.2 (hxy.trans hxo)]
  · cases hyo : y o
    · have hy : y.length < x.length := by
        apply hox.trans_le'
        rwa [← apply_eq_zero]
      convert hyo
      apply le_antisymm
      · simpa using hlt y hy .left
      · simpa using hlt y hy .right
    · rw [← lt_trunc_iff, ← Player.right_lt, ← hlt]
      · use o; aesop
      · simpa
    · rw [← trunc_lt_iff, ← Player.left_lt, ← hlt]
      · use o; aesop
      · simpa

theorem eq_of_length_le_of_forall_le_ge_iff {x y : SignExpansion} (hxy : y.length ≤ x.length)
    (hle : ∀ z, z.length < x.length → ∀ p : Player, p.LE z y ↔ p.LE z x) : x = y := by
  simp_rw [Player.forall_le_iff_le_iff_lt_iff_lt] at hle
  exact eq_of_length_le_of_forall_lt_iff hxy hle

theorem eq_of_length_eq_of_forall_lt_imp {x y : SignExpansion} (hxy : x.length = y.length)
    (hlt : ∀ z, z.length < x.length → ∀ p : Player, p.LT z x → p.LT z y) : x = y := by
  refine eq_of_length_le_of_forall_lt_iff hxy.ge fun z hz p ↦ ⟨fun hy ↦ ?_, hlt z hz p⟩
  contrapose! hy
  cases p with
  | left =>
    refine (hlt z hz .right (hy.lt_of_ne ?_)).le
    rintro rfl
    exact hz.false
  | right =>
    refine (hlt z hz .left (hy.lt_of_ne ?_)).le
    rintro rfl
    exact hz.false

theorem eq_of_length_eq_of_forall_le_ge {x y : SignExpansion} (hxy : x.length = y.length)
    (hle : ∀ z, z.length < x.length → ∀ p : Player, p.LE z y → p.LE z x) : x = y := by
  simp_rw [Player.forall_le_imp_le_iff_lt_imp_lt] at hle
  exact eq_of_length_eq_of_forall_lt_imp hxy hle

/-- Left truncations of `x` are cofinal in the set of smaller sequences to the left of `x`. -/
theorem exists_trunc_btwn_of_lt {x y : SignExpansion} (h : y < x) (hy : y.length < x.length) :
    ∃ o : NatOrdinal, o < x.length ∧ x ↾ o ∈ Set.Ico y x := by
  rw [lt_iff_toLex] at h
  obtain ⟨o, ho, ho'⟩ := h
  dsimp at ho'
  simp_rw [Set.mem_Ico, trunc_lt_iff]
  refine ⟨o, ?_, ?_⟩
  · contrapose! ho'
    rw [apply_of_length_le ho', apply_of_length_le (hy.le.trans ho')]
  · cases hyo : y o with
    | one => simp [hyo] at ho'
    | zero =>
      refine ⟨le_of_eq ?_, ?_⟩
      · ext a
        obtain ha | ha := lt_or_ge a o
        · aesop
        · rw [trunc_apply_of_le_coe (by simpa), apply_eq_zero_of_le ha hyo]
      · simpa [hyo] using ho'
    | neg_one =>
      constructor
      · apply le_of_lt
        use o
        aesop
      · rw [hyo, SignType.neg_one_lt_iff, le_iff_eq_or_lt, SignType.pos_iff] at ho'
        apply ho'.resolve_left
        grw [eq_comm, apply_eq_zero, not_le, ← hy]
        apply le_of_lt
        rw [← apply_ne_zero, hyo]
        decide

/-- Right truncations of `x` are cofinal in the set of smaller sequences to the right of `x`. -/
theorem exists_trunc_btwn_of_gt {x y : SignExpansion} (h : x < y) (hy : y.length < x.length) :
    ∃ o : NatOrdinal, o < x.length ∧ x ↾ o ∈ Set.Ioc x y := by
  revert h hy
  simpa [and_comm] using exists_trunc_btwn_of_lt (x := -x) (y := -y)

theorem lt_trunc_of_trunc_lt_trunc {x : SignExpansion} {a b : WithTop NatOrdinal} (hba : b ≤ a)
    (h : x ↾ a < x ↾ b) : x < x ↾ b := by
  cases b with
  | top => simp_all
  | coe b =>
    rw [← min_eq_right hba, ← trunc_trunc_eq, lt_trunc_iff] at h
    aesop

theorem trunc_lt_of_trunc_lt_trunc {x : SignExpansion} {a b : WithTop NatOrdinal} (hba : b ≤ a)
    (h : x ↾ b < x ↾ a) : x ↾ b < x := by
  revert hba h
  simpa using lt_trunc_of_trunc_lt_trunc (x := -x)

/-! ### Floor function -/

open Classical in
/-- The floor function on a function `NatOrdinal → SignType` "rounds" it downwards to the nearest
valid `SignExpansion`. -/
@[no_expose]
def floor (f : NatOrdinal → SignType) : SignExpansion :=
  if hf : IsUpperSet (f ⁻¹' {0}) then ⟨f, hf⟩ else
    let a := sInf (f ⁻¹' {0})
    haveI ha b : b < a → f b ≠ 0 := notMem_of_lt_csInf'
    { sign c := if c < a then f c else
        if f (sInf {b | a < b ∧ f b ≠ 0}) = -1 then
          if c = a then -1 else 1
        else 0
      isUpperSet_preimage_singleton_zero' := by
        by_cases h : f (sInf {b | a < b ∧ f b ≠ 0}) = -1
        · convert isUpperSet_empty
          aesop
        · convert IsUpperSet.Ici a
          aesop }

private theorem floor_of_eq_neg_one {f : NatOrdinal → SignType} (hf : ¬ IsUpperSet (f ⁻¹' {0}))
    (hf' : f (sInf {b | sInf (f ⁻¹' {0}) < b ∧ f b ≠ 0}) = -1) (c : NatOrdinal) :
    floor f c = if c < sInf (f ⁻¹' {0}) then f c else if c = sInf (f ⁻¹' {0}) then -1 else 1 := by
  simp_all [floor]

private theorem floor_of_eq_one {f : NatOrdinal → SignType} (hf : ¬ IsUpperSet (f ⁻¹' {0}))
    (hf' : f (sInf {b | sInf (f ⁻¹' {0}) < b ∧ f b ≠ 0}) = 1) (c : NatOrdinal) :
    floor f c = if c < sInf (f ⁻¹' {0}) then f c else 0 := by
  simp_all [floor]

private theorem nonempty_of_not_isUpperSet {f : NatOrdinal → SignType}
    (hf : ¬ IsUpperSet (f ⁻¹' {0})) :
    (f ⁻¹' {0}).Nonempty ∧ {b | sInf (f ⁻¹' {0}) < b ∧ f b ≠ 0}.Nonempty := by
  constructor
  · contrapose! hf
    rw [hf]
    exact isUpperSet_empty
  · simp_rw [IsUpperSet, Set.mem_preimage, Set.mem_singleton_iff, not_forall] at hf
    obtain ⟨a, b, hab, ha, hb⟩ := hf
    obtain rfl | hab := hab.eq_or_lt
    · contradiction
    · exact ⟨b, hab.trans_le' <| csInf_le' ha, hb⟩

theorem floor_of_isUpperSet {f : NatOrdinal → SignType} (hf : IsUpperSet (f ⁻¹' {0})) :
    floor f = ⟨f, hf⟩ :=
  dite_eq_left hf

@[simp]
theorem floor_coe (x : SignExpansion) : floor x = x :=
  floor_of_isUpperSet x.isUpperSet_preimage_singleton_zero

theorem floor_apply_of_lt_sInf {f : NatOrdinal → SignType} {a : NatOrdinal}
    (hf : a < sInf (f ⁻¹' {0})) : floor f a = f a := by
  rw [floor]
  split_ifs
  · rfl
  · simp [hf.not_ge]

theorem floor_lt_of_not_isUpperSet {f : NatOrdinal → SignType} (hf : ¬ IsUpperSet (f ⁻¹' {0})) :
    toLex ⇑(floor f) < toLex f := by
  obtain ⟨hf₁, hf₂⟩ := nonempty_of_not_isUpperSet hf
  have hf' := csInf_mem hf₁
  rw [floor, dite_eq_right hf]
  dsimp
  split_ifs with h
  · use sInf (f ⁻¹' {0})
    simp_all
  · refine ⟨sInf {b | sInf (f ⁻¹' {0}) < b ∧ f b ≠ 0}, ?_, ?_⟩
    · simp_rw [Pi.toLex_apply, ite_eq_left_iff, not_lt]
      intro a ha ha'
      by_contra ha₀
      obtain rfl | ha' := ha'.eq_or_lt
      · simp_all
      · exact notMem_of_lt_csInf' ha ⟨ha', Ne.symm ha₀⟩
    · dsimp
      rw [ite_eq_right]
      · obtain h | h | h := (f (sInf {b | sInf (f ⁻¹' {0}) < b ∧ f b ≠ 0})).trichotomy
        · contradiction
        · cases (csInf_mem hf₂).2 h
        · exact h ▸ zero_lt_one
      · exact (csInf_mem hf₂).1.not_gt

theorem floor_le (f : NatOrdinal → SignType) : toLex ⇑(floor f) ≤ toLex f := by
  by_cases hf : IsUpperSet (f ⁻¹' {0})
  · rw [floor_of_isUpperSet hf]; rfl
  · exact (floor_lt_of_not_isUpperSet hf).le

theorem floor_lt {f : NatOrdinal → SignType} {x : SignExpansion} :
    floor f < x ↔ toLex f < toLex ⇑x := by
  by_cases hf : IsUpperSet (f ⁻¹' {0})
  · rw [floor_of_isUpperSet hf]
    rfl
  obtain ⟨hf₁, hf₂⟩ := nonempty_of_not_isUpperSet hf
  have hf₁' := csInf_mem hf₁
  have hf₂' := csInf_mem hf₂
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, (floor_le f).trans_lt⟩
  dsimp at ha
  obtain ha' | ha' := lt_or_ge a (sInf (f ⁻¹' {0}))
  · rw [floor_apply_of_lt_sInf ha'] at ha
    exact ⟨a, fun b hb ↦ (floor_apply_of_lt_sInf (hb.trans ha')).symm.trans (ha.1 _ hb), ha.2⟩
  · obtain h | h | h := (f (sInf {b | sInf (f ⁻¹' {0}) < b ∧ f b ≠ 0})).trichotomy
    · simp_rw [floor_of_eq_neg_one hf h, ite_eq_right ha'.not_gt] at ha
      obtain rfl | ha' := ha'.eq_or_lt
      · rw [ite_eq_left rfl] at ha
        simp +contextual only [↓reduceIte] at ha
        obtain hx | hx | hx := (x (sInf (f ⁻¹' {0}))).trichotomy
        · simp [hx] at ha
        · refine ⟨sInf {b | sInf (f ⁻¹' {0}) < b ∧ f b ≠ 0}, fun b hb ↦ ?_, ?_⟩
          · obtain hb' | hb' := lt_or_ge b (sInf (f ⁻¹' {0}))
            · exact ha.1 b hb'
            · apply Eq.trans _ (x.isUpperSet_preimage_singleton_zero hb' hx).symm
              by_contra
              refine notMem_of_lt_csInf' hb ⟨hb'.lt_of_ne ?_, this⟩
              grind
          · dsimp
            rw [h, SignType.neg_one_lt_iff]
            exact (x.isUpperSet_preimage_singleton_zero hf₂'.1.le hx).ge
        · use sInf (f ⁻¹' {0})
          simp_all
      · rw [ite_eq_right ha'.ne'] at ha
        simpa using ha.2
    · cases hf₂'.2 h
    · simp_rw [floor_of_eq_one hf h, ite_eq_right ha'.not_gt] at ha
      obtain rfl | ha' := ha'.eq_or_lt
      · use sInf (f ⁻¹' {0})
        simp_all
      · apply (mt (x.isUpperSet_preimage_singleton_zero ha'.le) ha.2.ne' _).elim
        simpa using (ha.1 _ ha').symm

set_option backward.isDefEq.respectTransparency false in
theorem le_floor {f : NatOrdinal → SignType} {x : SignExpansion} :
    x ≤ floor f ↔ toLex ⇑x ≤ toLex f := by
  simpa using floor_lt.not

theorem gc_coe_floor : GaloisConnection (toLex ∘ (⇑·) : SignExpansion → _) (floor ∘ ofLex) :=
  fun _ _ ↦ le_floor.symm

/-- `floor` as a Galois coinsertion. -/
def gciFloor : GaloisCoinsertion (toLex ∘ (⇑·) : SignExpansion → _) (floor ∘ ofLex) where
  gc := gc_coe_floor
  u_l_le := by simp
  choice x h := (floor (ofLex x)).copy (ofLex x) (toLex_inj.1 (h.antisymm (gc_coe_floor.l_u_le x)))
  choice_eq x h := copy_eq ..

/-! ### Ceiling function -/

/-- The ceiling function on a function `NatOrdinal → SignType` "rounds" it upwards to the nearest
valid `SignExpansion`. -/
@[no_expose]
def ceil (f : NatOrdinal → SignType) : SignExpansion :=
  -floor (-f)

theorem ceil_of_isUpperSet {f : NatOrdinal → SignType} (hf : IsUpperSet (f ⁻¹' {0})) :
    ceil f = ⟨f, hf⟩ := by
  rw [ceil, floor_of_isUpperSet (by simpa)]
  simp

@[simp]
theorem ceil_coe (x : SignExpansion) : ceil x = x :=
  ceil_of_isUpperSet x.isUpperSet_preimage_singleton_zero

theorem ceil_apply_of_lt_sInf {f : NatOrdinal → SignType} {a : NatOrdinal}
    (hf : a < sInf (f ⁻¹' {0})) : ceil f a = f a := by
  rw [ceil, neg_apply, floor_apply_of_lt_sInf]
  · simp
  · simpa

theorem lt_ceil_of_not_isUpperSet {f : NatOrdinal → SignType} (h : ¬ IsUpperSet (f ⁻¹' {0})) :
    toLex f < toLex ⇑(ceil f) := by
  rw [ceil]
  simpa [Pi.Lex.lt_neg_iff] using floor_lt_of_not_isUpperSet (f := -f) (by simpa)

theorem le_ceil (f : NatOrdinal → SignType) : toLex f ≤ toLex ⇑(ceil f) := by
  rw [ceil]
  simpa [Pi.Lex.le_neg_iff] using floor_le (-f)

theorem lt_ceil {f : NatOrdinal → SignType} {x : SignExpansion} :
    x < ceil f ↔ toLex ⇑x < toLex f := by
  rw [ceil, SignExpansion.lt_neg, floor_lt]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem ceil_le {f : NatOrdinal → SignType} {x : SignExpansion} :
    ceil f ≤ x ↔ toLex f ≤ toLex ⇑x := by
  simpa using lt_ceil.not

theorem gc_ceil_coe : GaloisConnection (ceil ∘ ofLex) (toLex ∘ (⇑·) : SignExpansion → _) :=
  fun _ _ ↦ ceil_le

/-- `ceil` as a Galois insertion. -/
def giCeil : GaloisInsertion (ceil ∘ ofLex) (toLex ∘ (⇑·) : SignExpansion → _) where
  gc := gc_ceil_coe
  le_l_u := by simp
  choice x h := (ceil (ofLex x)).copy (ofLex x) (toLex_inj.1 ((gc_ceil_coe.le_u_l x).antisymm h))
  choice_eq x h := copy_eq ..

@[simp]
theorem floor_neg (f : NatOrdinal → SignType) : floor (-f) = -ceil f := by
  simp [ceil]

@[simp]
theorem ceil_neg (f : NatOrdinal → SignType) : ceil (-f) = -floor f := by
  simp [ceil]

theorem floor_le_ceil (f : NatOrdinal → SignType) : floor f ≤ ceil f :=
  (floor_le f).trans (le_ceil f)

theorem floor_lt_ceil_of_not_isUpperSet {f : NatOrdinal → SignType} (h : ¬ IsUpperSet (f ⁻¹' {0})) :
    floor f < ceil f :=
  (floor_lt_of_not_isUpperSet h).trans_le (le_ceil f)

/-! ### Complete linear order instance -/

instance : CompleteLattice SignExpansion :=
  fast_instance%
  { __ := instLinearOrder.toBiheytingAlgebra _
    __ := giCeil.liftCompleteLattice.toCompleteSemilatticeInf
    __ := gciFloor.liftCompleteLattice.toCompleteSemilatticeSup }

instance : CompleteLinearOrder SignExpansion where
  __ := LinearOrder.toBiheytingAlgebra _
  __ := instCompleteLattice
  __ := instLinearOrder

theorem coe_sInf (s : Set SignExpansion) :
    sInf s = ofLex (sInf ((fun x : SignExpansion ↦ toLex ⇑x) '' s)) := rfl

theorem coe_iInf {ι} (f : ι → SignExpansion) :
    ⨅ i, f i = ofLex (⨅ i : ι, toLex (⇑(f i))) := by
  rw [iInf, coe_sInf]
  congr
  aesop

theorem sInf_apply (s : Set SignExpansion) (i : NatOrdinal) :
    sInf s i = ⨅ x : {x : SignExpansion // x ∈ s ∧ ∀ j < i, x j = sInf s j}, x.val i := by
  rw [coe_sInf, Pi.ofLex_apply, Pi.Lex.sInf_apply]
  apply congrArg sInf
  aesop

theorem coe_sSup (s : Set SignExpansion) :
    sSup s = ofLex (sSup ((fun x : SignExpansion ↦ toLex ⇑x) '' s)) := rfl

theorem coe_iSup {ι} (f : ι → SignExpansion) :
    ⨆ i, f i = ofLex (⨆ i : ι, toLex (⇑(f i))) := by
  rw [iSup, coe_sSup]
  congr
  aesop

theorem sSup_apply (s : Set SignExpansion) (i : NatOrdinal) :
    sSup s i = ⨆ x : {x : SignExpansion // x ∈ s ∧ ∀ j < i, x j = sSup s j}, x.val i := by
  rw [coe_sSup, Pi.ofLex_apply, Pi.Lex.sSup_apply]
  apply congrArg sSup
  aesop

/-! ### Successor function -/

private def succFun (x : SignExpansion) [x.Small] (o : NatOrdinal) : SignType :=
  let o' := Small.length x
  if o < o' then x o else if o' < o then -1 else 1

private theorem succFun_ne_zero (x : SignExpansion) [x.Small] (o : NatOrdinal) :
    succFun x o ≠ 0 := by
  unfold succFun
  suffices ∀ o < Small.length x, x o ≠ 0 by aesop
  simp [apply_eq_zero]

/-- The successor of a small sign expansion is the unique sign expansion which covers it. -/
@[no_expose]
def succ (x : SignExpansion) [x.Small] : SignExpansion where
  sign := succFun x
  isUpperSet_preimage_singleton_zero' := by
    convert isUpperSet_empty
    ext o
    simpa using succFun_ne_zero x o

@[aesop simp]
theorem coe_succ (x : SignExpansion) [x.Small] : succ x =
    fun o ↦ if o < Small.length x then x o else if Small.length x < o then -1 else 1 :=
  (rfl)

@[simp]
theorem succ_apply_ne_zero (x : SignExpansion) [x.Small] (o : NatOrdinal) : succ x o ≠ 0 :=
  succFun_ne_zero x o

@[simp]
theorem length_succ (x : SignExpansion) [x.Small] : (succ x).length = ⊤ :=
  length_eq_top.2 <| succ_apply_ne_zero x

theorem succ_apply_of_lt {x : SignExpansion} [x.Small] {o : NatOrdinal} (ho : o < x.length) :
    succ x o = x o :=
  ite_eq_left (by simpa)

@[simp]
theorem succ_apply_smallLength {x : SignExpansion} [x.Small] :
    succ x (Small.length x) = 1 := by
  aesop

theorem succ_apply_of_eq {x : SignExpansion} {o : NatOrdinal} (ho : x.length = o) :
    haveI := Small.of_length_le_coe ho.le
    succ x o = 1 := by
  generalize_proofs
  rw [← Small.length_eq ho, succ_apply_smallLength]

theorem succ_apply_of_gt {x : SignExpansion} {o : NatOrdinal} (ho : x.length < o) :
    haveI := Small.of_length_le_coe ho.le
    succ x o = -1 := by
  aesop (add simp [lt_asymm])

theorem lt_succ (x : SignExpansion) [x.Small] : x < succ x :=
  ⟨Small.length x, by aesop⟩

@[simp]
theorem apply_lt_succ_apply_iff {x : SignExpansion} [x.Small] {o : NatOrdinal} :
    x o < succ x o ↔ length x = o := by
  rw [← Small.coe_length x, WithTop.coe_inj]
  aesop (add apply unsafe le_antisymm)

@[simp]
theorem succ_apply_lt_apply_iff {x : SignExpansion} [x.Small] {o : NatOrdinal} :
    succ x o < x o ↔ length x < o := by
  refine ⟨by aesop, fun ho ↦ ?_⟩
  rw [succ_apply_of_gt ho, apply_of_length_le ho.le]
  decide

@[simp]
theorem succ_apply_eq_apply_iff {x : SignExpansion} [x.Small] {o : NatOrdinal} :
    succ x o = x o ↔ o < length x := by
  refine ⟨fun ho ↦ ?_, succ_apply_of_lt⟩
  contrapose! ho
  obtain ho | ho := ho.lt_or_eq
  · exact (succ_apply_lt_apply_iff.2 ho).ne
  · exact (apply_lt_succ_apply_iff.2 ho).ne'

theorem succ_apply_ne_apply_iff {x : SignExpansion} [x.Small] {o : NatOrdinal} :
    succ x o ≠ x o ↔ length x ≤ o := by
  simp

@[simp]
theorem apply_le_succ_apply_iff {x : SignExpansion} [x.Small] {o : NatOrdinal} :
    x o ≤ succ x o ↔ o ≤ length x := by
  rw [le_iff_lt_or_eq', apply_lt_succ_apply_iff, succ_apply_eq_apply_iff, le_iff_eq_or_lt']

@[simp]
theorem succ_apply_le_apply_iff {x : SignExpansion} [x.Small] {o : NatOrdinal} :
    succ x o ≤ x o ↔ length x ≠ o := by
  rw [← not_lt, apply_lt_succ_apply_iff, ne_eq]

theorem covBy_succ (x : SignExpansion) [x.Small] : x ⋖ succ x := by
  refine ⟨lt_succ x, fun y ↦ ?_⟩
  rw [lt_iff_toLex]
  rintro ⟨i, hi₁, hi₂⟩ ⟨j, hj₁, hj₂⟩
  dsimp at hi₁ hi₂ hj₁ hj₂
  obtain hij | rfl | hji := lt_trichotomy i j
  · rw [hj₁ i hij, apply_lt_succ_apply_iff] at hi₂
    rw [← WithTop.coe_lt_coe, ← hi₂] at hij
    simp [succ_apply_of_gt hij] at hj₂
  · have := (Small.length_eq <| apply_lt_succ_apply_iff.1 (hi₂.trans hj₂)).symm
    generalize_proofs at this
    simp_all
  · rw [← hi₁ j hji, apply_lt_succ_apply_iff] at hj₂
    apply hi₂.ne'
    rw [← Small.length_eq hj₂] at hji
    rw [apply_eq_zero_of_le hji.le (by simpa using (hi₁ _ hji).symm), eq_comm, apply_eq_zero]
    exact le_of_lt (by simpa using hji)

/-! ### Predecessor function -/

/-- The predecessor of a small sign expansion is the unique sign expansion which is
covered by it. -/
@[no_expose]
def pred (x : SignExpansion) [x.Small] : SignExpansion :=
  -(succ (-x))

@[aesop simp]
theorem coe_pred (x : SignExpansion) [x.Small] : pred x =
    fun o ↦ if o < Small.length x then x o else if Small.length x < o then 1 else -1 := by
  unfold pred
  aesop

@[simp]
theorem pred_apply_ne_zero (x : SignExpansion) [x.Small] (o : NatOrdinal) : pred x o ≠ 0 := by
  simp [pred]

@[simp]
theorem length_pred (x : SignExpansion) [x.Small] : (pred x).length = ⊤ :=
  length_eq_top.2 <| pred_apply_ne_zero x

theorem pred_apply_of_lt {x : SignExpansion} [x.Small] {o : NatOrdinal} (ho : o < x.length) :
    pred x o = x o := by
  aesop

@[simp]
theorem pred_apply_smallLength {x : SignExpansion} [x.Small] :
    pred x (Small.length x) = -1 := by
  aesop

theorem pred_apply_of_eq {x : SignExpansion} {o : NatOrdinal} (ho : x.length = o) :
    haveI := Small.of_length_le_coe ho.le
    pred x o = -1 := by
  generalize_proofs
  rw [← Small.length_eq ho, pred_apply_smallLength]

theorem pred_apply_of_gt {x : SignExpansion} {o : NatOrdinal} (ho : x.length < o) :
    haveI := Small.of_length_le_coe ho.le
    succ x o = -1 := by
  aesop (add simp [lt_asymm])

theorem pred_lt (x : SignExpansion) [x.Small] : pred x < x :=
  ⟨Small.length x, by aesop⟩

@[simp]
theorem pred_apply_lt_apply_iff {x : SignExpansion} [x.Small] {o : NatOrdinal} :
    pred x o < x o ↔ length x = o := by
  rw [pred, neg_apply, SignType.neg_lt, ← neg_apply, apply_lt_succ_apply_iff, length_neg]

@[simp]
theorem apply_lt_pred_apply_iff {x : SignExpansion} [x.Small] {o : NatOrdinal} :
    x o < pred x o ↔ length x < o := by
  rw [pred, neg_apply, SignType.lt_neg, ← neg_apply, succ_apply_lt_apply_iff, length_neg]

@[simp]
theorem pred_apply_eq_apply_iff {x : SignExpansion} [x.Small] {o : NatOrdinal} :
    pred x o = x o ↔ o < length x := by
  rw [pred, neg_apply, neg_eq_iff_eq_neg, ← neg_apply, succ_apply_eq_apply_iff, length_neg]

theorem pred_apply_ne_apply_iff {x : SignExpansion} [x.Small] {o : NatOrdinal} :
    pred x o ≠ x o ↔ length x ≤ o := by
  simp

@[simp]
theorem pred_apply_le_apply_iff {x : SignExpansion} [x.Small] {o : NatOrdinal} :
    pred x o ≤ x o ↔ o ≤ length x := by
  rw [le_iff_lt_or_eq, pred_apply_lt_apply_iff, pred_apply_eq_apply_iff, le_iff_eq_or_lt']

@[simp]
theorem apply_le_pred_apply_iff {x : SignExpansion} [x.Small] {o : NatOrdinal} :
    x o ≤ pred x o ↔ length x ≠ o := by
  rw [← not_lt, pred_apply_lt_apply_iff, ne_eq]

theorem pred_covBy (x : SignExpansion) [x.Small] : pred x ⋖ x := by
  rw [pred, SignExpansion.neg_covBy]
  exact covBy_succ _

@[simp]
theorem succ_neg (x : SignExpansion) [x.Small] : succ (-x) = -pred x := by
  simp [pred]

@[simp]
theorem pred_neg (x : SignExpansion) [x.Small] : pred (-x) = -succ x := by
  simp [pred]

end SignExpansion

/-! ## Cast from ordinals -/

namespace NatOrdinal
open SignExpansion

variable {o₁ o₂ : NatOrdinal}

/-- Returns the sign expansion with the corresponding number of `1`s. -/
def toSignExpansion : NatOrdinal ↪o SignExpansion :=
  .ofStrictMono (⊤ ↾ ·) <| by
    refine fun x y h ↦ ⟨x, ?_⟩
    aesop (add apply unsafe [lt_trans])

instance : Coe NatOrdinal SignExpansion where
  coe x := x.toSignExpansion

@[aesop simp]
theorem coe_toSignExpansion (o : NatOrdinal) :
    ⇑(o : SignExpansion) = fun i : NatOrdinal ↦ if i < o then 1 else 0 := by
  unfold toSignExpansion
  aesop

@[simp] theorem top_trunc (o : NatOrdinal) : ⊤ ↾ o = o := rfl
@[simp] theorem bot_trunc (o : NatOrdinal) : ⊥ ↾ o = -o := by aesop

@[simp]
theorem length_toSignExpansion (o : NatOrdinal) : length o = o := by
  simp [← top_trunc]

theorem toSignExpansion_apply_of_lt (h : o₂ < o₁) : toSignExpansion o₁ o₂ = 1 := by
  aesop

theorem toSignExpansion_apply_of_le (h : o₁ ≤ o₂) : toSignExpansion o₁ o₂ = 0 := by
  aesop

instance _root_.SignExpansion.natCast : NatCast SignExpansion where
  natCast n := (n : NatOrdinal)

instance _root_.SignExpansion.intCast : IntCast SignExpansion where
  intCast
  | .ofNat n => n
  | .negSucc n => -(n + 1 :)

instance _root_.SignExpansion.one : One SignExpansion where
  one := (1 : ℕ)

@[simp]
theorem toSignExpansion_natCast (n : ℕ) : NatOrdinal.toSignExpansion n = n :=
  rfl

@[simp]
theorem toSignExpansion_zero : toSignExpansion 0 = 0 := by
  aesop

@[simp]
theorem toSignExpansion_one : toSignExpansion 1 = 1 := by
  simpa using! toSignExpansion_natCast 1

instance (o : NatOrdinal) : o.toSignExpansion.Small := ⟨by simp⟩

instance : Uncountable SignExpansion :=
  toSignExpansion.injective.uncountable

end NatOrdinal

namespace SignExpansion

@[aesop simp]
theorem coe_natCast (n : ℕ) :
    ⇑(n : SignExpansion) = fun i : NatOrdinal ↦ if i < n then 1 else 0 :=
  NatOrdinal.coe_toSignExpansion n

@[aesop simp]
theorem coe_one :
    ⇑(1 : SignExpansion) = fun i : NatOrdinal ↦ if i = 0 then 1 else 0 := by
  simp_rw [← NatOrdinal.toSignExpansion_one, NatOrdinal.coe_toSignExpansion, Order.lt_one_iff]

@[simp] theorem one_apply_zero : (1 : SignExpansion) 0 = 1 := by aesop

private theorem zero_lt_one : (0 : SignExpansion) < 1 := by
  use 0
  simp

instance : ZeroLEOneClass SignExpansion where
  zero_le_one := zero_lt_one.le

instance : NeZero (1 : SignExpansion) where
  out := zero_lt_one.ne'

@[simp] theorem natCast_zero : (0 : ℕ) = (0 : SignExpansion) := NatOrdinal.toSignExpansion_zero
@[simp] theorem natCast_one : (1 : ℕ) = (1 : SignExpansion) := rfl

@[simp] theorem length_natCast (n : ℕ) : length n = n := NatOrdinal.length_toSignExpansion n
@[simp] theorem length_one : length 1 = 1 := by simpa using length_natCast 1

theorem natCast_strictMono : StrictMono (Nat.cast (R := SignExpansion)) :=
  fun m n h ↦ NatOrdinal.toSignExpansion.strictMono (by simpa)

@[simp, norm_cast] theorem natCast_le_natCast_iff {m n : ℕ} : (m : SignExpansion) ≤ n ↔ m ≤ n :=
  natCast_strictMono.le_iff_le
@[simp, norm_cast] theorem natCast_lt_natCast_iff {m n : ℕ} : (m : SignExpansion) < n ↔ m < n :=
  natCast_strictMono.lt_iff_lt
@[simp, norm_cast] theorem natCast_inj {m n : ℕ} : (m : SignExpansion) = n ↔ m = n :=
  natCast_strictMono.injective.eq_iff

@[simp]
theorem zero_le_natCast (n : ℕ) : 0 ≤ (n : SignExpansion) := by
  simpa using natCast_le_natCast_iff (m := 0)

@[simp, norm_cast]
theorem natCast_pos_iff {n : ℕ} : 0 < (n : SignExpansion) ↔ 0 < n := by
  simpa using natCast_lt_natCast_iff (m := 0)

instance : SignExpansion.Small 1 := ⟨by simp⟩
instance (n : ℕ) : SignExpansion.Small n := ⟨by simp⟩

@[simp] theorem intCast_natCast (n : ℕ) : (n : ℤ) = (n : SignExpansion) := rfl
@[simp] theorem intCast_zero : (0 : ℤ) = (0 : SignExpansion) := NatOrdinal.toSignExpansion_zero
@[simp] theorem intCast_one : (1 : ℤ) = (1 : SignExpansion) := rfl

@[simp]
theorem intCast_neg (n : ℤ) : (-n : ℤ) = -(n : SignExpansion) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => simp
    | succ => rfl
  | negSucc n =>
    rw [Int.neg_negSucc, intCast_natCast, ← neg_neg ((n + 1 :) : SignExpansion)]
    rfl

@[simp]
theorem length_intCast (n : ℤ) : length n = n.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

instance (n : ℤ) : SignExpansion.Small n := ⟨by simp⟩

theorem intCast_strictMono : StrictMono (Int.cast (R := SignExpansion)) := by
  intro m n h
  obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg <;> obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using h
  · contrapose! h
    trans 0 <;> simp
  · obtain rfl | hn := eq_or_ne n 0
    · simpa using h
    apply lt_of_le_of_lt (b := 0)
    · simp
    · simpa [Nat.pos_iff_ne_zero]
  · simpa using h

@[simp, norm_cast] theorem intCast_le_intCast_iff {m n : ℤ} : (m : SignExpansion) ≤ n ↔ m ≤ n :=
  intCast_strictMono.le_iff_le
@[simp, norm_cast] theorem intCast_lt_intCast_iff {m n : ℤ} : (m : SignExpansion) < n ↔ m < n :=
  intCast_strictMono.lt_iff_lt
@[simp, norm_cast] theorem intCast_inj {m n : ℤ} : (m : SignExpansion) = n ↔ m = n :=
  intCast_strictMono.injective.eq_iff

@[aesop simp]
theorem coe_cast (s : SignType) : ⇑(s : SignExpansion) = fun i ↦ if i = 0 then s else 0 := by
  cases s <;> aesop

@[simp] theorem cast_apply_zero (s : SignType) : (s : SignExpansion) 0 = s := by aesop

@[simp] theorem cast_eq_zero_iff (s : SignType) : (s : SignExpansion) = 0 ↔ s = 0 := by
  cases s <;> simp
@[simp] theorem cast_eq_one_iff (s : SignType) : (s : SignExpansion) = 1 ↔ s = 1 := by
  cases s <;> simp
@[simp] theorem cast_eq_neg_one_iff (s : SignType) : (s : SignExpansion) = -1 ↔ s = -1 := by
  cases s <;> simp

@[simp]
theorem trunc_one (x : SignExpansion) : x ↾ 1 = x 0 := by
  ext o
  obtain rfl | ho := eq_or_ne o 0
  · simp [trunc_apply_of_coe_lt]
  · aesop

end SignExpansion

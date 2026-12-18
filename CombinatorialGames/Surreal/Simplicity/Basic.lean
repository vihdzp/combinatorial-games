/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.SignExpansion.Simplicity
public import CombinatorialGames.SignExpansion.Surreal

/-!
# Simplicity relation

Informally, the surreal numbers are often portrayed as an infinite tree, extending downwards
infinitely. In this diagram, the horizontal axis represents the standard order relation. The
vertical axis, and the branches of the tree, represent the so-called *simplicity relation*, which
can also be understood as the prefix relation on their sign sequences.

This file defines said relation and proves its basic properties.
-/

public noncomputable section

namespace Surreal
open SignExpansion

/-! ## Simplicity relation -/

/--
The simplicity relation on surreals.

It is defined so that `x ⊑ y` whenever the sign expansion of `x` is a prefix of the sign expansion
of `y`.
-/
@[expose]
def sle (x y : Surreal) : Prop :=
  Simplicity.of x.toSignExpansion ≤ Simplicity.of y.toSignExpansion

/--
The strict simplicity relation on surreals.

It is defined so that `x ⊏ y` whenever the sign expansion of `x` is a strict prefix of the sign
expansion of `y`.
-/
@[expose]
def slt (x y : Surreal) : Prop :=
  Simplicity.of x.toSignExpansion < Simplicity.of y.toSignExpansion

@[inherit_doc] notation:50 x:50 " ⊑ " y:50 => sle x y
recommended_spelling "sle" for "⊑" in [sle, «term_⊑_»]

@[inherit_doc] notation:50 x:50 " ⊏ " y:50 => slt x y
recommended_spelling "slt" for "⊏" in [slt, «term_⊏_»]

theorem sle_def {x y : Surreal} :
    x ⊑ y ↔ Simplicity.of x.toSignExpansion ≤ Simplicity.of y.toSignExpansion :=
  .rfl

theorem slt_def {x y : Surreal} :
    x ⊏ y ↔ Simplicity.of x.toSignExpansion < Simplicity.of y.toSignExpansion :=
  .rfl

@[simp] theorem sle_refl (x : Surreal) : x ⊑ x := le_rfl
theorem sle_rfl {x : Surreal} : x ⊑ x := le_rfl

theorem sle_trans {x y z : Surreal} (hxy : x ⊑ y) (hyz : y ⊑ z) : x ⊑ z := le_trans hxy hyz

alias sle.trans := sle_trans

theorem sle_antisymm {x y : Surreal} (hxy : x ⊑ y) (hyx : y ⊑ x) : x = y := by
  simpa using hxy.antisymm hyx

alias sle.antisymm := sle_antisymm

theorem sle_of_slt {x y : Surreal} (hxy : x ⊏ y) : x ⊑ y := hxy.le

alias slt.sle := sle_of_slt

theorem slt_iff_sle_and_ne {x y : Surreal} : x ⊏ y ↔ x ⊑ y ∧ x ≠ y := by
  simp [sle, slt, lt_iff_le_and_ne]

@[simp]
theorem trunc_sle (x : Surreal) (o : NatOrdinal) : x.trunc o ⊑ x := by
  rw [sle, toSignExpansion_trunc, Simplicity.of_le_of, length_trunc, ← trunc_trunc_eq,
    length_toSignExpansion, trunc_of_length_le (length_toSignExpansion _).le]

@[simp]
theorem trunc_slt_iff {x : Surreal} {o : NatOrdinal} : x.trunc o ⊏ x ↔ o < x.birthday := by
  simp [slt_iff_sle_and_ne]

alias ⟨_, trunc_slt⟩ := trunc_slt_iff

theorem sle_iff_trunc_eq {x y : Surreal} : x ⊑ y ↔ y.trunc x.birthday = x := by
  rw [sle, Simplicity.of_le_of, length_toSignExpansion, ← toSignExpansion_trunc,
    toSignExpansion.eq_iff_eq]

theorem birthday_le_of_sle {x y : Surreal} (h : x ⊑ y) : x.birthday ≤ y.birthday := by
  simpa using Simplicity.length_monotone h

theorem birthday_lt_of_slt {x y : Surreal} (h : x ⊏ y) : x.birthday < y.birthday := by
  simpa using Simplicity.length_strictMono h

@[simp]
theorem forall_sle_iff {x : Surreal} {P : Surreal → Prop} :
    (∀ ⦃y⦄, y ⊑ x → P y) ↔ ∀ o, P (x.trunc o) := by
  constructor
  · exact fun H o ↦ H (trunc_sle x o)
  · intro H y hy
    rw [sle_iff_trunc_eq] at hy
    rw [← hy]
    exact H _

@[simp]
theorem exists_sle_iff {x : Surreal} {P : Surreal → Prop} :
    (∃ y, y ⊑ x ∧ P y) ↔ ∃ o, P (x.trunc o) := by
  constructor
  · rintro ⟨y, hyx, hy⟩
    rw [← sle_iff_trunc_eq.1 hyx] at hy
    exact ⟨_, hy⟩
  · rintro ⟨o, ho⟩
    exact ⟨_, trunc_sle x o, ho⟩

@[simp]
theorem forall_slt_iff {x : Surreal} {P : Surreal → Prop} :
    (∀ ⦃y⦄, y ⊏ x → P y) ↔ ∀ o < x.birthday, P (x.trunc o) := by
  constructor
  · exact fun H o ho ↦ H (trunc_slt ho)
  · intro H y hy
    rw [← sle_iff_trunc_eq.1 hy.sle]
    exact H _ (birthday_lt_of_slt hy)

@[simp]
theorem exists_slt_iff {x : Surreal} {P : Surreal → Prop} :
    (∃ y, y ⊏ x ∧ P y) ↔ ∃ o < x.birthday, P (x.trunc o) := by
  constructor
  · rintro ⟨y, hyx, hy⟩
    rw [← sle_iff_trunc_eq.1 hyx.sle] at hy
    exact ⟨_, birthday_lt_of_slt hyx, hy⟩
  · rintro ⟨o, hox, ho⟩
    exact ⟨_, trunc_slt hox, ho⟩

@[simp] theorem zero_sle {x : Surreal} : 0 ⊑ x := by simp [sle]
@[simp] theorem zero_slt_iff {x : Surreal} : 0 ⊏ x ↔ x ≠ 0 := by simp [slt_iff_sle_and_ne, eq_comm]

@[simp]
theorem _root_.NatOrdinal.toSurreal_sle_toSurreal_iff {a b : NatOrdinal} : a ⊑ b ↔ a ≤ b := by
  simp [sle]

@[simp]
theorem _root_.NatOrdinal.toSurreal_slt_toSurreal_iff {a b : NatOrdinal} : a ⊏ b ↔ a < b := by
  simp [slt]

@[simp]
theorem natCast_sle_natCast_iff {a b : ℕ} : a ⊑ b ↔ a ≤ b := by
  simp [sle]

@[simp]
theorem natCast_slt_natCast_iff {a b : ℕ} : a ⊏ b ↔ a < b := by
  simp [slt]

@[simp]
theorem neg_sle_neg_iff {x y : Surreal} : -x ⊑ -y ↔ x ⊑ y := by
  simp [sle]

@[simp]
theorem neg_slt_neg_iff {x y : Surreal} : -x ⊏ -y ↔ x ⊏ y := by
  simp [slt]

theorem neg_sle_iff {x y : Surreal} : -x ⊑ y ↔ x ⊑ -y := by
  rw [← neg_sle_neg_iff, neg_neg]

theorem neg_slt_iff {x y : Surreal} : -x ⊏ y ↔ x ⊏ -y := by
  rw [← neg_slt_neg_iff, neg_neg]

@[simp]
theorem one_sle_iff {x : Surreal} : 1 ⊑ x ↔ 0 < x := by
  rw [sle, toSignExpansion_one, Simplicity.of_one_le_iff,
    Simplicity.val_of, toSignExpansion_apply, Surreal.trunc_zero_left,
    SignType.orderingEquiv_symm_eq_one_iff, cmp_eq_gt_iff]

@[simp]
theorem neg_one_sle_iff {x : Surreal} : -1 ⊑ x ↔ x < 0 := by
  rw [neg_sle_iff, one_sle_iff, neg_pos]

/-! ## Canonical forms -/

/--
The canonical game for a surreal.

This can be visualized as a Hackenbush game made out of a single stack, where pluses correspond to
red edges and minuses correspond to blue edges.

If you want a representative for the surreal and don't care for its specific form, use
`Surreal.out`.
-/
def toIGame : Surreal ↪o IGame :=
  .ofStrictMono (fun x ↦ x.toSignExpansion.toIGame) <| by
    apply id
    intro x y h
    dsimp
    rwa [toIGame_lt_toIGame_iff, toSignExpansion.lt_iff_lt]

@[simp]
theorem toIGame_toSignExpansion (x : Surreal) : x.toSignExpansion.toIGame = x.toIGame :=
  (rfl)

theorem toIGame_mem_moves_toIGame_of_sle {x y : Surreal} {p : Player}
    (hxy : y ⊑ x) (hp : p.LT y x) : toIGame y ∈ (toIGame x).moves p := by
  apply toIGame_mem_moves_toIGame_of_simplicity hxy
  cases p <;> simpa

theorem toIGame_mem_moves_toIGame_of_slt {x y : Surreal} {p : Player}
    (hxy : y ⊏ x) (hp : p.LE y x) : toIGame y ∈ (toIGame x).moves p := by
  apply toIGame_mem_moves_toIGame_of_simplicity' hxy
  cases p <;> simpa

theorem toIGame_trunc_mem_moves_toIGame {x : Surreal} {o : NatOrdinal}
    {p : Player} (hp : p.LT (x.trunc o) x) :
    toIGame (x.trunc o) ∈ (toIGame x).moves p :=
  toIGame_mem_moves_toIGame_of_sle (trunc_sle x o) hp

@[simp]
theorem forall_mem_moves_toIGame {x : Surreal} {p : Player} {P : IGame → Prop} :
    (∀ y ∈ x.toIGame.moves p, P y) ↔
      ∀ o < x.birthday, p.LT (x.trunc o) x → P (toIGame (x.trunc o)) := by
  dsimp [toIGame]
  rw [SignExpansion.forall_mem_moves_toIGame]
  simp only [length_toSignExpansion, WithTop.forall_lt_coe, toSignExpansion_trunc]
  congr! with o ho
  cases p <;>
  · dsimp [Player.LT]
    rw! [← toSignExpansion_trunc, toSignExpansion.lt_iff_lt]
    rfl

@[simp]
theorem exists_mem_moves_toIGame {x : Surreal} {p : Player} {P : IGame → Prop} :
    (∃ y ∈ x.toIGame.moves p, P y) ↔
      ∃ o < x.birthday, p.LT (x.trunc o) x ∧ P (toIGame (x.trunc o)) := by
  dsimp [toIGame]
  rw [SignExpansion.exists_mem_moves_toIGame]
  simp only [length_toSignExpansion, WithTop.exists_lt_coe, toSignExpansion_trunc]
  congr! with o ho
  cases p <;>
  · dsimp [Player.LT]
    rw! [← toSignExpansion_trunc, toSignExpansion.lt_iff_lt]
    rfl

instance numeric_toIGame (x : Surreal) : x.toIGame.Numeric :=
  SignExpansion.numeric_toIGame _

@[simp]
theorem mk_toIGame (x : Surreal) : mk x.toIGame = x :=
  (SignExpansion.mk_toIGame _).trans (toSurreal_toSignExpansion _)

@[simp]
theorem birthday_toIGame (x : Surreal) : x.toIGame.birthday = x.birthday := by
  apply (SignExpansion.birthday_toIGame _).trans
  simp [Small.length]

theorem isUnreversed_toIGame (x : Surreal) : x.toIGame.IsUnreversed :=
  SignExpansion.isUnreversed_toIGame _

end Surreal
end

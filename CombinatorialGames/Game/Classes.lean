/-
Copyright (c) 2025 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios, Kim Morrison, Fox Thomson
-/
module

public import CombinatorialGames.Game.IGame
public import CombinatorialGames.Tactic.AddInstances

import CombinatorialGames.Tactic.Register
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Set.Finite.Lattice

/-!
# Classes of games

This file collects multiple basic classes of games, so as to make them available on most files. We
develop their theory elsewhere.

## Dicotic games

A game is dicotic when every non-zero subposition has both left and right moves. The lawnmower
theorem (proven in {module -checked}`CombinatorialGames.Game.Small`) shows that every dicotic game
is small.

## Impartial games

We define an impartial game as one where every subposition is equivalent to its negative. This is a
weaker definition than that found in the literature (which requires equality, rather than
equivalence), but this is still strong enough to prove the Sprague--Grundy theorem, as well as
closure under the basic arithmetic operations of multiplication and division.

## Numeric games

A game is `Numeric` if all the Left options are strictly smaller than all the Right options, and all
those options are themselves numeric. In terms of combinatorial games, the numeric games have
"frozen"; you can only make your position worse by playing, and Left is some definite "number" of
moves ahead (or behind) Right.

## Short games

A combinatorial game is `Short` if it has only finitely many subpositions. In particular, this means
there is a finite set of moves at every point.

We historically defined `Short x` as data, which we then used to enable some degree of computation
on combinatorial games. This functionality is now implemented through the `game_cmp` tactic instead.
-/

universe u

@[expose] public section

open Pointwise
@[simp]
theorem Set.finite_neg {α : Type*} [InvolutiveNeg α] {s : Set α} : (-s).Finite ↔ s.Finite := by
  rw [← Set.image_neg_eq_neg, Set.finite_image_iff (by simp)]

namespace IGame

/-! ### Hereditary properties -/

/-- A game satisfies a property hereditarily when every subposition satisfies it. -/
def Hereditarily (P : IGame → Prop) (x : IGame) : Prop :=
  P x ∧ ∀ p, ∀ y ∈ x.moves p, Hereditarily P y
termination_by x
decreasing_by igame_wf

theorem hereditarily_def {P : IGame → Prop} {x : IGame}
    : Hereditarily P x ↔ P x ∧ ∀ p, ∀ y ∈ x.moves p, Hereditarily P y := by
  rw [Hereditarily]

theorem iff_hereditarily
    {P Q : IGame → Prop} {x : IGame} (hQ : ∀ x, Q x ↔ P x ∧ ∀ p, ∀ y ∈ x.moves p, Q y)
    : Q x ↔ Hereditarily P x := by
  rw [hQ, hereditarily_def]
  congr! 4
  exact iff_hereditarily hQ
termination_by x
decreasing_by igame_wf

namespace Hereditarily
variable {P : IGame → Prop} {x y : IGame}

protected theorem mk (hx : P x) (H : ∀ p, ∀ y ∈ x.moves p, Hereditarily P y)
    : Hereditarily P x := by
  rw [hereditarily_def]
  exact ⟨hx, H⟩

protected theorem prop (hx : Hereditarily P x) : P x := by
  rw [hereditarily_def] at hx
  exact hx.1

protected theorem of_mem_moves {p : Player} (hy : y ∈ x.moves p) (hx : Hereditarily P x)
    : Hereditarily P y := by
  rw [hereditarily_def] at hx
  exact hx.2 _ _ hy

protected theorem subposition (h : Subposition y x) (hx : Hereditarily P x) : Hereditarily P y := by
  induction x using moveRecOn with
  | ind x IH
  obtain ⟨p, z, hz, hy⟩ := subposition_iff_exists.1 h
  obtain rfl | hy := wsubposition_iff_eq_or_subposition.1 hy
  · exact .of_mem_moves hz hx
  · exact IH p z hz hy (hx.of_mem_moves hz)

protected theorem wsubposition (h : WSubposition y x) (hx : Hereditarily P x)
    : Hereditarily P y := by
  obtain rfl | hy := wsubposition_iff_eq_or_subposition.1 h
  · exact hx
  · exact hx.subposition hy

protected theorem imp {x : IGame} {Q : IGame → Prop} (hPQ : ∀ x, P x → Q x) (hx : Hereditarily P x)
    : Hereditarily Q x :=
  .mk (hPQ x hx.prop) fun p y hy ↦ .imp hPQ (hx.of_mem_moves hy)
termination_by x
decreasing_by igame_wf

end Hereditarily

theorem hereditarily_iff_forall_wsubposition {P : IGame → Prop} {x : IGame}
    : Hereditarily P x ↔ ∀ y, WSubposition y x → P y := by
  refine ⟨
    fun hx y hy ↦ (hx.wsubposition hy).prop,
    fun H ↦ .mk (H _ (WSubposition.refl x)) fun p y hy ↦ ?_
  ⟩
  rw [hereditarily_iff_forall_wsubposition]
  exact fun z hz ↦ H _ <| hz.trans (.of_mem_moves hy)
termination_by x
decreasing_by igame_wf

@[simp]
theorem hereditarily_zero_iff {P : IGame → Prop} : Hereditarily P 0 ↔ P 0 := by
  rw [hereditarily_iff_forall_wsubposition]
  simp

theorem hereditarily_neg_iff {P : IGame → Prop} {x : IGame} (hP : ∀ x, P (-x) ↔ P x)
    : Hereditarily P (-x) ↔ Hereditarily P x := by
  simp_rw [hereditarily_iff_forall_wsubposition]
  rw [(Equiv.neg _).forall_congr_left]
  simp [hP]

/-! ### Dicotic games -/

/-- A game `x` is dicotic if both players can move from every nonempty subposition of `x`. -/
@[mk_iff dicotic_def']
class inductive Dicotic : IGame → Prop where
  | protected mk {x : IGame} : (xᴸ = ∅ ↔ xᴿ = ∅) → (∀ p, ∀ y ∈ x.moves p, Dicotic y) → Dicotic x

theorem dicotic_def {x : IGame} : Dicotic x ↔ Hereditarily (fun y ↦ yᴸ = ∅ ↔ yᴿ = ∅) x :=
  iff_hereditarily dicotic_def'

namespace Dicotic
variable {x y : IGame}

protected theorem hereditarily (x : IGame) [Dicotic x] : Hereditarily (fun y ↦ yᴸ = ∅ ↔ yᴿ = ∅) x :=
  dicotic_def.1 ‹_›

protected theorem of_mem_moves {p : Player} [hx : Dicotic x] (h : y ∈ x.moves p) : Dicotic y := by
  rw [dicotic_def] at hx ⊢
  exact hx.of_mem_moves h

protected theorem subposition [hx : Dicotic x] (h : Subposition y x) : Dicotic y := by
  rw [dicotic_def] at hx ⊢
  exact hx.subposition h

protected theorem wsubposition [hx : Dicotic x] (h : WSubposition y x) : Dicotic y := by
  rw [dicotic_def] at hx ⊢
  exact hx.wsubposition h

/-- `dicotic` eagerly adds all possible `Dicotic` hypotheses. -/
elab "dicotic" : tactic =>
  addInstances <| .mk [``Dicotic.of_mem_moves, ``Dicotic.subposition, ``Dicotic.wsubposition]

theorem eq_zero_iff [Dicotic x] : x = 0 ↔ ∃ p, x.moves p = ∅ := by
  have := (Dicotic.hereditarily x).prop
  simp_all [Player.exists, IGame.ext_iff]

theorem ne_zero_iff [Dicotic x] : x ≠ 0 ↔ ∀ p, (x.moves p).Nonempty := by
  simpa using eq_zero_iff.not

theorem moves_eq_empty_iff [Dicotic x] : ∀ p q, x.moves p = ∅ ↔ x.moves q = ∅ :=
  Player.const_of_left_eq_right' (Dicotic.hereditarily x).prop

@[simp]
protected instance zero : Dicotic 0 := by apply Dicotic.mk <;> simp

protected instance neg (x : IGame) [Dicotic x] : Dicotic (-x) := by
  rwa [dicotic_def, hereditarily_neg_iff, ← dicotic_def]
  simp [iff_comm]

@[simp]
theorem neg_iff {x : IGame} : Dicotic (-x) ↔ Dicotic x :=
  ⟨fun _ ↦ by simpa using Dicotic.neg (-x), fun _ ↦ .neg x⟩

protected instance add (x y : IGame) [Dicotic x] [Dicotic y] : Dicotic (x + y) := by
  apply Dicotic.mk
  · simp [moves_eq_empty_iff left right]
  · intro p
    rw [forall_mem_moves_add]
    refine ⟨?_, ?_⟩
    all_goals
      intro z hz
      dicotic
      exact Dicotic.add ..
termination_by (x, y)
decreasing_by igame_wf

protected instance sub (x y : IGame) [Dicotic x] [Dicotic y] : Dicotic (x + y) := .add ..

protected instance nsmul (n : ℕ) (x : IGame) [Dicotic x] : Dicotic (n • x) := by
  induction n with
  | zero => simp
  | succ n => rw [succ_nsmul]; infer_instance

protected instance zsmul (n : ℤ) (x : IGame) [Dicotic x] : Dicotic (n • x) := by
  induction n using Int.negInduction with
  | nat n => rw [natCast_zsmul]; infer_instance
  | neg _ n => rw [neg_zsmul]; infer_instance

end Dicotic

/-! ## Self-negative games -/

/--
An auxiliary typeclass for games which are equivalent to their own negative. This allows us to
generalize results about impartial games.
-/
@[mk_iff]
class NegSelfEquiv (x : IGame) : Prop where
  neg_equiv (x) : -x ≈ x

namespace NegSelfEquiv
variable {x y : IGame} [hx : NegSelfEquiv x] [hy : NegSelfEquiv y]

attribute [simp] neg_equiv
@[simp]
theorem equiv_neg (x : IGame) [NegSelfEquiv x] : x ≈ -x := (neg_equiv _).symm

@[simp]
protected instance zero : NegSelfEquiv 0 := ⟨by simp⟩

theorem sub_equiv (x y : IGame) [NegSelfEquiv y] : x - y ≈ x + y := add_congr_right (neg_equiv y)

theorem add_self_equiv (x : IGame) [NegSelfEquiv x] : x + x ≈ 0 := by
  nth_grw 2 [← neg_equiv x]
  rw [← sub_eq_add_neg]
  exact sub_self_equiv x

@[simp]
protected theorem neg_iff {x : IGame} : NegSelfEquiv (-x) ↔ NegSelfEquiv x := by
  simp [negSelfEquiv_iff, antisymmRel_comm]

protected instance neg (x : IGame) [NegSelfEquiv x] : NegSelfEquiv (-x) := ⟨by simp⟩

protected instance add (x y : IGame) [NegSelfEquiv x] [NegSelfEquiv y] : NegSelfEquiv (x + y) where
  neg_equiv := by grw [neg_add, neg_equiv, neg_equiv]

protected instance sub (x y : IGame) [NegSelfEquiv x] [NegSelfEquiv y] : NegSelfEquiv (x - y) :=
  .add x (-y)

theorem le_comm : x ≤ y ↔ y ≤ x := by
  rw [← IGame.neg_le_neg_iff, (neg_equiv y).le_congr (neg_equiv x)]

@[simp]
theorem not_lt (x y : IGame) [NegSelfEquiv x] [NegSelfEquiv y] : ¬ x < y := by
  apply (lt_asymm · ?_)
  rwa [← IGame.neg_lt_neg_iff, (neg_equiv x).lt_congr (neg_equiv y)]

@[simp]
theorem not_playerLT (x y : IGame) [NegSelfEquiv x] [NegSelfEquiv y] (p : Player) : ¬ p.LT x y := by
  cases p <;> simp

/--
By setting `y = 0`, we find that in a self-negative game, either the first player always wins,
or the second player always wins.
-/
theorem equiv_or_fuzzy (x y : IGame) [NegSelfEquiv x] [NegSelfEquiv y] : x ≈ y ∨ x ‖ y := by
  obtain (h | h | h | h) := lt_or_antisymmRel_or_gt_or_incompRel x y
  · cases not_lt x y h
  · exact .inl h
  · cases not_lt y x h
  · exact .inr h

@[simp]
theorem not_equiv_iff : x ≉ y ↔ x ‖ y :=
  ⟨(equiv_or_fuzzy x y).resolve_left, IncompRel.not_antisymmRel⟩

@[simp]
theorem not_fuzzy_iff : ¬ x ‖ y ↔ x ≈ y := not_iff_comm.1 not_equiv_iff

@[simp]
theorem le_iff_equiv : x ≤ y ↔ x ≈ y := ⟨fun h ↦ ⟨h, le_comm.1 h⟩, And.left⟩

theorem ge_iff_equiv : y ≤ x ↔ x ≈ y := le_iff_equiv.trans antisymmRel_comm

@[simp]
theorem playerLE_iff_equiv {p : Player} : p.LE x y ↔ x ≈ y := by
  cases p with
  | left => exact le_iff_equiv
  | right => exact ge_iff_equiv

theorem lf_iff_fuzzy : x ⧏ y ↔ x ‖ y := by simp [comm]
theorem gf_iff_fuzzy : y ⧏ x ↔ x ‖ y := by simp

omit hx in
/-- This lemma doesn't require `x` to be self-negative. -/
theorem equiv_iff_add_equiv_zero : x ≈ y ↔ x + y ≈ 0 := by
  rw [← add_equiv_add_iff_right, (add_self_equiv y).antisymmRel_congr_right]

omit hy in
/-- This lemma doesn't require `y` to be self-negative. -/
theorem equiv_iff_add_equiv_zero' : x ≈ y ↔ x + y ≈ 0 := by
  rw [← add_equiv_add_iff_left, (add_self_equiv x).antisymmRel_congr_left, antisymmRel_comm]

omit hx in
/-- This lemma doesn't require `x` to be self-negative. -/
theorem fuzzy_iff_add_fuzzy_zero : x ‖ y ↔ x + y ‖ 0 := by
  rw [← add_fuzzy_add_iff_right, (add_self_equiv y).incompRel_congr_right]

omit hy in
/-- This lemma doesn't require `y` to be self-negative. -/
theorem fuzzy_iff_add_fuzzy_zero' : x ‖ y ↔ x + y ‖ 0 := by
  rw [← add_fuzzy_add_iff_left, (add_self_equiv x).incompRel_congr_left, incompRel_comm]

end NegSelfEquiv

/-! ## "Weakly" impartial games -/

/--
A weakly impartial game is one that's hereditarily *equivalent* to its negative.

This is more general than `Impartial`, since we don't require `x = -x`. Despite this, the
Sprague-Grundy theorem still holds: see `IGame.nim_grundy_equiv`.

In such a game, both players have the same payoffs at any subposition.
-/
@[mk_iff weaklyImpartial_def']
class inductive WeaklyImpartial : IGame → Prop where
  | protected mk {x : IGame}
    : -x ≈ x → (∀ p, ∀ y ∈ x.moves p, WeaklyImpartial y) → WeaklyImpartial x

theorem weaklyImpartial_def {x : IGame} : x.WeaklyImpartial ↔ Hereditarily (fun y ↦ -y ≈ y) x :=
  iff_hereditarily weaklyImpartial_def'

namespace WeaklyImpartial
variable {x y : IGame}

protected theorem hereditarily (x : IGame) [WeaklyImpartial x] : Hereditarily (fun y ↦ -y ≈ y) x :=
  weaklyImpartial_def.1 ‹_›

@[aesop unsafe 50% apply]
protected theorem of_mem_moves {p : Player} [hx : WeaklyImpartial x] (h : y ∈ x.moves p)
    : WeaklyImpartial y := by
  rw [weaklyImpartial_def] at hx ⊢
  exact hx.of_mem_moves h

protected theorem subposition [hx : WeaklyImpartial x] (h : Subposition y x)
    : WeaklyImpartial y := by
  rw [weaklyImpartial_def] at hx ⊢
  exact hx.subposition h

protected theorem wsubposition [hx : WeaklyImpartial x] (h : WSubposition y x)
    : WeaklyImpartial y := by
  rw [weaklyImpartial_def] at hx ⊢
  exact hx.wsubposition h

/-- `weakly_impartial` eagerly adds all possible `WeaklyImpartial` hypotheses. -/
elab "weakly_impartial" : tactic =>
  addInstances <| .mk
    [``WeaklyImpartial.of_mem_moves, ``WeaklyImpartial.subposition, ``WeaklyImpartial.wsubposition]

instance toNegSelfEquiv (x : IGame) [WeaklyImpartial x] : NegSelfEquiv x where
  neg_equiv := (WeaklyImpartial.hereditarily x).prop

@[simp]
protected instance zero : WeaklyImpartial 0 := by rw [weaklyImpartial_def]; simp

protected instance neg (x : IGame) [WeaklyImpartial x] : WeaklyImpartial (-x) := by
  rwa [weaklyImpartial_def, hereditarily_neg_iff, ← weaklyImpartial_def]
  simp [antisymmRel_comm]

@[simp]
protected theorem neg_iff : WeaklyImpartial (-x) ↔ WeaklyImpartial x :=
  ⟨fun _ ↦ by simpa using WeaklyImpartial.neg (-x), fun _ ↦ .neg x⟩

protected instance add (x y : IGame) [WeaklyImpartial x] [WeaklyImpartial y]
    : WeaklyImpartial (x + y) := by
  apply WeaklyImpartial.mk
  · rw [neg_add]
    exact add_congr (NegSelfEquiv.neg_equiv x) (NegSelfEquiv.neg_equiv y)
  · simp_rw [forall_mem_moves_add]
    intro p
    constructor
    all_goals intro z hz; weakly_impartial; exact .add ..
termination_by (x, y)
decreasing_by igame_wf

protected instance sub (x y : IGame) [WeaklyImpartial x] [WeaklyImpartial y]
    : WeaklyImpartial (x - y) :=
  .add x (-y)

/- The product instance is proven in `Game.Impartial.Multiplication`. -/

theorem fuzzy_of_mem_moves [WeaklyImpartial x] {p : Player} (hy : y ∈ x.moves p) : y ‖ x := by
  weakly_impartial
  cases p with
  | left => symm; simpa using left_lf hy
  | right => simpa using lf_right hy

private theorem equiv_iff_forall_fuzzy' [WeaklyImpartial x] [WeaklyImpartial y]
    : x ≈ y ↔ (∀ z ∈ xᴸ, z ‖ y) ∧ (∀ z ∈ yᴿ, x ‖ z) := by
  rw [← NegSelfEquiv.le_iff_equiv, le_iff_forall_lf]
  congr! with z hz z hz
  all_goals weakly_impartial; simp [incompRel_comm]

theorem equiv_iff_forall_fuzzy [WeaklyImpartial x] [WeaklyImpartial y] (p : Player)
    : x ≈ y ↔ (∀ z ∈ x.moves p, z ‖ y) ∧ (∀ z ∈ y.moves (-p), x ‖ z) := by
  cases p with
  | left => exact equiv_iff_forall_fuzzy' ..
  | right =>
    rw [antisymmRel_comm, equiv_iff_forall_fuzzy', and_comm]
    simp_rw [incompRel_comm]
    rfl

theorem fuzzy_iff_exists_equiv [WeaklyImpartial x] [WeaklyImpartial y] (p : Player)
    : x ‖ y ↔ (∃ z ∈ x.moves p, z ≈ y) ∨ (∃ z ∈ y.moves (-p), x ≈ z) := by
  rw [← NegSelfEquiv.not_equiv_iff, equiv_iff_forall_fuzzy p, not_and_or]
  simp_rw [not_forall, ← exists_prop]
  congr! with _ h _ h
  all_goals weakly_impartial; exact NegSelfEquiv.not_fuzzy_iff

theorem equiv_zero [WeaklyImpartial x] (p : Player) : x ≈ 0 ↔ ∀ y ∈ x.moves p, y ‖ 0 := by
  rw [equiv_iff_forall_fuzzy p]; simp

theorem fuzzy_zero [WeaklyImpartial x] (p : Player) : x ‖ 0 ↔ ∃ y ∈ x.moves p, y ≈ 0 := by
  rw [fuzzy_iff_exists_equiv p]; simp

/--
A **strategy stealing** argument. If there's a move in `x`, such that any immediate move could
have also been reached in the first turn, then `x` is won by the first player.
-/
theorem fuzzy_zero_of_forall_exists
    [WeaklyImpartial x]
    {p : Player} (hy : y ∈ x.moves p) (H : ∀ z ∈ y.moves p, ∃ w ∈ x.moves p, z ≈ w)
    : x ‖ 0 := by
  apply (NegSelfEquiv.equiv_or_fuzzy _ _).resolve_left fun hx ↦ ?_
  weakly_impartial
  rw [equiv_zero] at hx
  obtain ⟨z, hz, hz'⟩ := (fuzzy_zero _).1 (hx y hy)
  obtain ⟨w, hw, hw'⟩ := H z hz
  exact (hx w hw).not_antisymmRel (hw'.symm.trans hz')

end WeaklyImpartial

/-! ## Impartial games -/

/--
An impartial game is one that's hereditarily *equal* to its negative.

Note that many theorems about impartial games hold under the `WeaklyImpartial` assumption, or the
even weaker `NegSelfEquiv` assumption.
-/
@[mk_iff impartial_def']
class inductive Impartial : IGame → Prop where
  | protected mk {x : IGame} : -x = x → (∀ p, ∀ y ∈ x.moves p, Impartial y) → Impartial x

theorem impartial_def {x : IGame} : x.Impartial ↔ Hereditarily (fun y ↦ -y = y) x :=
  iff_hereditarily impartial_def'

namespace Impartial
variable {x y : IGame}

protected theorem hereditarily (x : IGame) [Impartial x] : Hereditarily (fun y ↦ -y = y) x :=
  impartial_def.1 ‹_›

@[aesop unsafe 50% apply]
protected theorem of_mem_moves {p : Player} [hx : Impartial x] (h : y ∈ x.moves p)
    : Impartial y := by
  rw [impartial_def] at hx ⊢
  exact hx.of_mem_moves h

protected theorem subposition [hx : Impartial x] (h : Subposition y x) : Impartial y := by
  rw [impartial_def] at hx ⊢
  exact hx.subposition h

protected theorem wsubposition [hx : Impartial x] (h : WSubposition y x) : Impartial y := by
  rw [impartial_def] at hx ⊢
  exact hx.wsubposition h

/-- `impartial` eagerly adds all possible `Impartial` hypotheses. -/
elab "impartial" : tactic =>
  addInstances <| .mk [``Impartial.of_mem_moves, ``Impartial.subposition, ``Impartial.wsubposition]

@[simp, game_cmp]
theorem neg_eq (x : IGame) [hx : Impartial x] : -x = x := hx.hereditarily.prop

instance toWeaklyImpartial (x : IGame) [Impartial x] : WeaklyImpartial x := by
  rw [weaklyImpartial_def]
  exact (Impartial.hereditarily _).imp fun y hy ↦ hy.antisymmRel

@[simp]
protected instance zero : Impartial 0 := by rw [impartial_def]; simp

protected instance neg (x : IGame) [Impartial x] : Impartial (-x) := by
  rwa [impartial_def, hereditarily_neg_iff, ← impartial_def]
  simp [eq_comm]

@[simp]
protected theorem neg_iff {x : IGame} : Impartial (-x) ↔ Impartial x :=
  ⟨fun _ ↦ by simpa using Impartial.neg (-x), fun _ ↦ .neg x⟩

protected instance add (x y : IGame) [Impartial x] [Impartial y] : Impartial (x + y) := by
  apply Impartial.mk
  · simp [add_comm]
  · simp_rw [forall_mem_moves_add]
    intro p
    constructor
    all_goals intro z hz; impartial; exact .add ..
termination_by (x, y)
decreasing_by igame_wf

protected instance sub (x y : IGame) [Impartial x] [Impartial y] : Impartial (x - y) := .add x (-y)

protected instance mul (x y : IGame) [Impartial x] : Impartial (x * y) := by
  apply Impartial.mk
  · simp [← neg_mul]
  · simp_rw [forall_mem_moves_mul, mulOption]
    intro p q a ha b hb
    impartial
    have := Impartial.mul a y
    have := Impartial.mul x b
    have := Impartial.mul a b
    infer_instance
termination_by (x, y)
decreasing_by igame_wf

protected instance mul' (x y : IGame) [Impartial y] : Impartial (x * y) := by
  rw [mul_comm]
  infer_instance

protected instance mulOption (x y a b : IGame) [Impartial x] [Impartial a]
    : Impartial (mulOption x y a b) :=
  .sub ..

protected instance mulOption' (x y a b : IGame) [Impartial y] [Impartial b]
    : Impartial (mulOption x y a b) :=
  .sub ..

protected instance mulOption'' (x y a b : IGame) [Impartial a] [Impartial b]
    : Impartial (mulOption x y a b) :=
  .sub ..

open Pointwise in
@[simp]
theorem neg_moves (x : IGame) [Impartial x] (p : Player) : - x.moves p = x.moves p := by
  ext y
  constructor <;> intro hy
  · rw [Set.mem_neg] at hy
    have := Impartial.of_mem_moves hy
    rw [Impartial.neg_iff] at this
    rwa [← neg_eq y]
  · impartial
    simpa

theorem moves_congr (x : IGame) [Impartial x] (p q : Player) : x.moves p = x.moves q := by
  apply Player.const_of_left_eq_right _ p q
  conv_rhs => rw [← neg_eq x, moves_neg]
  simp

instance toDicotic (x : IGame) [Impartial x] : Dicotic x := by
  apply Dicotic.mk
  · rw [moves_congr x left right]
  · intro p y hy
    impartial
    exact toDicotic y
termination_by x
decreasing_by igame_wf

end Impartial

/-! ## Numeric games -/

/--
A game `!{s | t}` is numeric if everything in `s` is less than everything in `t`, and if this
property is satisfied hereditarily.

The `Surreal` numbers are built as the quotient of numeric games under equivalence.
-/
@[mk_iff numeric_def']
class inductive Numeric : IGame → Prop where
  | protected mk {x : IGame}
    : (∀ y ∈ xᴸ, ∀ z ∈ xᴿ, y < z) → (∀ p, ∀ y ∈ x.moves p, Numeric y) → Numeric x

theorem numeric_def {x : IGame} : Numeric x ↔ Hereditarily (fun w ↦ ∀ y ∈ wᴸ, ∀ z ∈ wᴿ, y < z) x :=
  iff_hereditarily numeric_def'

namespace Numeric
variable {x y z : IGame}

protected theorem hereditarily (x : IGame) [Numeric x]
    : Hereditarily (fun w ↦ ∀ y ∈ wᴸ, ∀ z ∈ wᴿ, y < z) x :=
  numeric_def.1 ‹_›

@[aesop unsafe 50% apply]
protected theorem of_mem_moves {p : Player} [hx : Numeric x] (h : y ∈ x.moves p) : Numeric y := by
  rw [numeric_def] at hx ⊢
  exact hx.of_mem_moves h

protected theorem subposition [hx : Numeric x] (h : Subposition y x) : Numeric y := by
  rw [numeric_def] at hx ⊢
  exact hx.subposition h

protected theorem wsubposition [hx : Numeric x] (h : WSubposition y x) : Numeric y := by
  rw [numeric_def] at hx ⊢
  exact hx.wsubposition h

/-- `numeric` eagerly adds all possible `Numeric` hypotheses. -/
elab "numeric" : tactic =>
  addInstances <| .mk [``Numeric.of_mem_moves, ``Numeric.subposition, ``Numeric.wsubposition]

theorem left_lt_right [Numeric x] (hy : y ∈ xᴸ) (hz : z ∈ xᴿ) : y < z :=
  (Numeric.hereditarily x).prop y hy z hz

@[simp]
protected instance zero : Numeric 0 := by rw [numeric_def]; simp

@[simp]
protected instance one : Numeric 1 := by rw [numeric_def']; simp

protected instance subtype (x : Subtype Numeric) : Numeric x := x.prop
protected instance moves {x : IGame} [Numeric x] {p : Player} (y : x.moves p) : Numeric y :=
  .of_mem_moves y.prop

protected theorem le_of_not_le {x y : IGame} [Numeric x] [Numeric y] : ¬ x ≤ y → y ≤ x := by
  rw [lf_iff_exists_le, le_iff_forall_lf]
  rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩) <;> constructor <;> intro a ha h'
  · numeric
    exact left_lf_of_le h' hz (Numeric.le_of_not_le (left_lf_of_le h ha))
  · exact (left_lt_right hz ha).not_ge (h'.trans h)
  · exact (left_lt_right ha hz).not_ge (h.trans h')
  · numeric
    exact lf_right_of_le h' hz (Numeric.le_of_not_le (lf_right_of_le h ha))
termination_by x
decreasing_by igame_wf

protected theorem le_total (x y : IGame) [Numeric x] [Numeric y] : x ≤ y ∨ y ≤ x := by
  rw [or_iff_not_imp_left]
  exact Numeric.le_of_not_le

protected theorem lt_of_not_ge [Numeric x] [Numeric y] (h : ¬ x ≤ y) : y < x :=
  (Numeric.le_of_not_le h).lt_of_not_ge h

@[simp]
protected theorem not_le [Numeric x] [Numeric y] : ¬ x ≤ y ↔ y < x :=
  ⟨Numeric.lt_of_not_ge, not_le_of_gt⟩

@[simp]
protected theorem not_lt [Numeric x] [Numeric y] : ¬ x < y ↔ y ≤ x := not_iff_comm.1 Numeric.not_le

protected theorem le_or_gt (x y : IGame) [Numeric x] [Numeric y] : x ≤ y ∨ y < x := by
  rw [← Numeric.not_le]
  exact em _

protected theorem lt_or_ge (x y : IGame) [Numeric x] [Numeric y] : x < y ∨ y ≤ x := by
  rw [← Numeric.not_lt]
  exact em _

theorem not_fuzzy (x y : IGame) [Numeric x] [Numeric y] : ¬ x ‖ y := by
  simpa [not_incompRel_iff_symmGen, Relation.SymmGen] using Numeric.le_total x y

theorem lt_or_equiv_or_gt (x y : IGame) [Numeric x] [Numeric y] : x < y ∨ x ≈ y ∨ y < x := by
  simp_rw [← Numeric.not_le]; tauto

/--
To prove a game is numeric, it suffices to show the left options are less or fuzzy
to the right options.
-/
theorem mk_of_lf (h₁ : ∀ y ∈ xᴸ, ∀ z ∈ xᴿ, y ⧏ z) (h₂ : ∀ p, ∀ y ∈ x.moves p, Numeric y)
    : Numeric x :=
  .mk (fun y hy z hz ↦ (@Numeric.not_le z y (h₂ _ z hz) (h₂ _ y hy)).1 (h₁ y hy z hz)) h₂

theorem le_iff_forall_lt [Numeric x] [Numeric y]
    : x ≤ y ↔ (∀ z ∈ xᴸ, z < y) ∧ (∀ z ∈ yᴿ, x < z) := by
  rw [le_iff_forall_lf]
  congr! with z hz z hz <;> numeric <;> rw [Numeric.not_le]

theorem lt_iff_exists_le [Numeric x] [Numeric y]
    : x < y ↔ (∃ z ∈ yᴸ, x ≤ z) ∨ (∃ z ∈ xᴿ, z ≤ y) := by
  rw [← Numeric.not_le, lf_iff_exists_le]

theorem left_lt [Numeric x] (h : y ∈ xᴸ) : y < x := by numeric; simpa using left_lf h

theorem lt_right [Numeric x] (h : y ∈ xᴿ) : x < y := by numeric; simpa using lf_right h

protected theorem playerLT [Numeric x] {p : Player} (h : y ∈ x.moves p) : p.LT y x := by
  cases p with
  | left => exact left_lt h
  | right => exact lt_right h

protected instance neg (x : IGame) [Numeric x] : Numeric (-x) := by
  rwa [numeric_def, hereditarily_neg_iff, ← numeric_def]
  aesop

@[simp]
theorem neg_iff {x : IGame} : Numeric (-x) ↔ Numeric x :=
  ⟨fun _ ↦ by simpa using Numeric.neg (-x), fun _ ↦ Numeric.neg x⟩

protected instance add (x y : IGame) [Numeric x] [Numeric y] : Numeric (x + y) := by
  apply Numeric.mk <;> simp only [moves_add, Set.mem_union, Set.mem_image]
  · rintro _ (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) _ (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    any_goals simpa using left_lt_right ha hb
    all_goals
      trans x + y
      · simpa using left_lt ha
      · simpa using lt_right hb
  · rintro p _ (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
    all_goals numeric; exact Numeric.add ..
termination_by (x, y)
decreasing_by igame_wf

protected instance sub (x y : IGame) [Numeric x] [Numeric y] : Numeric (x - y) := .add ..

protected instance nsmul (n : ℕ) (x : IGame) [Numeric x] : Numeric (n • x) := by
  induction n with
  | zero => simp
  | succ n => rw [succ_nsmul]; infer_instance

protected instance zsmul (n : ℤ) (x : IGame) [Numeric x] : Numeric (n • x) := by
  induction n using Int.negInduction with
  | nat n => rw [natCast_zsmul]; infer_instance
  | neg _ n => rw [neg_zsmul]; infer_instance

protected instance natCast (n : ℕ) : Numeric n := by simpa using Numeric.nsmul n 1

protected instance ofNat (n : ℕ) [n.AtLeastTwo] : Numeric ofNat(n) := inferInstanceAs (Numeric n)

protected instance intCast : ∀ n : ℤ, Numeric n
  | .ofNat n => inferInstanceAs (Numeric n)
  | .negSucc n => inferInstanceAs (Numeric (-(n + 1)))

end Numeric

/-! ## Short games -/

/--
A short game is one with finitely many subpositions. That is, the left and right sets are
finite, and the same is true for every subposition.
-/
@[mk_iff short_def']
class inductive Short : IGame → Prop where
  | protected mk' {x : IGame}
    : (∀ p, (x.moves p).Finite) → (∀ p, ∀ y ∈ x.moves p, Short y) → Short x

theorem short_def {x : IGame} : Short x ↔ Hereditarily (fun y ↦ ∀ p, (y.moves p).Finite) x :=
  iff_hereditarily short_def'

namespace Short
variable {x y : IGame}

protected theorem mk {x : IGame} (H : ∀ p, (x.moves p).Finite ∧ ∀ y ∈ x.moves p, Short y)
    : Short x :=
  .mk' (fun p ↦ (H p).1) (fun p ↦ (H p).2)

protected theorem hereditarily (x : IGame) [Short x]
    : Hereditarily (fun y ↦ ∀ p, (y.moves p).Finite) x :=
  short_def.1 ‹_›

@[aesop unsafe 50% apply]
protected theorem of_mem_moves {p : Player} [hx : Short x] (h : y ∈ x.moves p) : Short y := by
  rw [short_def] at hx ⊢
  exact hx.of_mem_moves h

protected theorem subposition [hx : Short x] (h : Subposition y x) : Short y := by
  rw [short_def] at hx ⊢
  exact hx.subposition h

protected theorem wsubposition [hx : Short x] (h : WSubposition y x) : Short y := by
  rw [short_def] at hx ⊢
  exact hx.wsubposition h

/-- `short` eagerly adds all possible `Short` hypotheses. -/
elab "short" : tactic =>
  addInstances <| .mk [``Short.of_mem_moves, ``Short.subposition, ``Short.wsubposition]

theorem finite_moves (p : Player) (x : IGame) [Short x] : (x.moves p).Finite :=
  (Short.hereditarily x).prop p

instance (p : Player) (x : IGame) [Short x] : Finite (x.moves p) :=
  (Short.finite_moves _ x).to_subtype

theorem finite_setOfPred_subposition (x : IGame) [Short x] : {y | Subposition y x}.Finite := by
  induction x using IGame.moveRecOn generalizing ‹x.Short› with
  | ind x ih
  convert Set.finite_iUnion fun p => (finite_moves p x).biUnion fun y hy ↦
    (@ih p y hy (.of_mem_moves hy)).insert y
  rw [Set.mem_eq_mem, subposition_iff_exists]
  simp [wsubposition_iff_eq_or_subposition]

instance (x : IGame) [Short x] : Finite {y | Subposition y x} :=
  (Short.finite_setOfPred_subposition x).to_subtype

theorem _root_.IGame.short_iff_finite_setOfPred_subposition {x : IGame}
    : Short x ↔ {y | Subposition y x}.Finite := by
  refine ⟨@finite_setOfPred_subposition x, fun h ↦ .mk fun p ↦ ⟨?_, ?_⟩⟩
  on_goal 1 => refine h.subset fun y hy ↦ ?_
  on_goal 2 => refine fun y hy ↦ short_iff_finite_setOfPred_subposition.2 <| h.subset fun z hz ↦ ?_
  all_goals igame_wf
termination_by x
decreasing_by igame_wf

@[simp]
protected instance zero : Short 0 := by rw [short_def]; simp

@[simp]
protected instance one : Short 1 := by rw [short_def']; simp

protected instance neg (x : IGame) [Short x] : Short (-x) := by
  rwa [short_def, hereditarily_neg_iff, ← short_def]
  simp [and_comm]

@[simp]
theorem neg_iff {x : IGame} : Short (-x) ↔ Short x :=
  ⟨fun _ ↦ by simpa using Short.neg (-x), fun _ ↦ Short.neg x⟩

protected instance add (x y : IGame) [Short x] [Short y] : Short (x + y) := by
  refine .mk fun p ↦ ⟨?_, ?_⟩
  · simpa using ⟨(finite_moves _ x).image _, (finite_moves _ y).image _⟩
  · rw [forall_mem_moves_add]
    constructor
    all_goals intro z hz; short; exact Short.add ..
termination_by (x, y)
decreasing_by igame_wf

protected instance sub (x y : IGame) [Short x] [Short y] : Short (x - y) := .add ..

protected instance natCast : ∀ n : ℕ, Short n
  | 0 => inferInstanceAs (Short 0)
  | n + 1 => have := Short.natCast n; inferInstanceAs (Short (n + 1))

protected instance ofNat (n : ℕ) [n.AtLeastTwo] : Short ofNat(n) := inferInstanceAs (Short n)

protected instance intCast : ∀ n : ℤ, Short n
  | .ofNat n => inferInstanceAs (Short n)
  | .negSucc n => inferInstanceAs (Short (-(n + 1)))

protected instance mul (x y : IGame) [Short x] [Short y] : Short (x * y) := by
  refine .mk fun p ↦ ⟨?_, ?_⟩
  · simpa [Set.image_union] using ⟨
      (finite_moves _ x).image2 _ (finite_moves _ y),
      (finite_moves _ x).image2 _ (finite_moves _ y)
    ⟩
  · rw [forall_mem_moves_mul]
    intro p' a ha b hb
    replace ha := Short.of_mem_moves ha
    replace hb := Short.of_mem_moves hb
    have := Short.mul a y
    have := Short.mul x b
    have := Short.mul a b
    rw [mulOption]
    infer_instance
termination_by (x, y)
decreasing_by igame_wf

protected instance mulOption (x y a b : IGame) [Short x] [Short y] [Short a] [Short b]
    : Short (mulOption x y a b) :=
  .sub ..

end Short
end IGame

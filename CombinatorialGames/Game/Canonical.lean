/-
Copyright (c) 2025 Tristan Figueroa-Reid. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tristan Figueroa-Reid, Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Game.Birthday

/-!
# Canonical games

This file defines functions for hereditarily removing all dominated and reversible positions from a
game, and uses them to define the canonical (or simplest) form of a short game.

## Dominated moves

Let `x` be a game. We say that `y ∈ xᴸ` is dominated by `z ∈ xᴸ` if `y < z`. Intuitively, Left will
always prefer moving to `z` than to `y`, so we can completely ignore `y`. Dominated moves for Right
are defined analogously.

We define `undominate x` by hereditarily removing all dominated positions, and prove
`undominate x ≈ x` for any *short* game. See `undominate_equiv`.

Note that the short hypothesis is indispensible, since e.g. `undominate ω = 0`.

## Reversible moves

Let `x` be a game. We say that `y ∈ xᴸ` is reversible through `z ∈ yᴿ` if `z ≤ x`. Intuitively,
after Left moves to `y`, Right can revert all their progress by moving to `z`, so they might as
well do this. Reversible moves for Right are defined analogously.
-/

open Pointwise in
theorem Set.neg_iUnion {ι α} [Neg α] (f : ι → Set α) : - ⋃ i, f i = ⋃ i, -f i := preimage_iUnion

public noncomputable section

universe u

namespace IGame

/-! ## Undominating games -/

/--
A hereditarily undominated game is one where no move is dominated, and such that every
subposition satisfies this same property.
-/
def IsUndominated (x : IGame) : Prop :=
  ∀ p, ∀ y ∈ x.moves p, IsUndominated y ∧ ∀ z ∈ x.moves p, ¬ p.LT y z
termination_by x
decreasing_by igame_wf

theorem isUndominated_def {x : IGame}
    : IsUndominated x ↔ ∀ p, ∀ y ∈ x.moves p, IsUndominated y ∧ ∀ z ∈ x.moves p, ¬ p.LT y z := by
  rw [IsUndominated]

namespace IsUndominated

theorem of_mem_moves {x y : IGame} {p : Player} (hy : y ∈ x.moves p) (h : IsUndominated x)
    : IsUndominated y := by
  rw [isUndominated_def] at h
  exact (h p y hy).1

theorem wsubposition {x y : IGame} (hy : WSubposition y x) (h : IsUndominated x)
    : IsUndominated y :=
  forall_wsubposition h hy fun _ _ hx _ ↦ hx.of_mem_moves

theorem subposition {x y : IGame} (hy : Subposition y x) (h : IsUndominated x) : IsUndominated y :=
  h.wsubposition hy.wsubposition

theorem not_lt_of_mem_moves
    {x y z : IGame} {p : Player} (h : IsUndominated x) (hy : y ∈ x.moves p) (hz : z ∈ x.moves p)
    : ¬ p.LT y z := by
  rw [isUndominated_def] at h
  exact (h p y hy).2 z hz

theorem not_lt_of_mem_moves_left {x y z : IGame} (h : IsUndominated x) (hy : y ∈ xᴸ) (hz : z ∈ xᴸ)
    : ¬ y < z :=
  not_lt_of_mem_moves h hy hz

theorem not_lt_of_mem_moves_right {x y z : IGame} (h : IsUndominated x) (hy : y ∈ xᴿ) (hz : z ∈ xᴿ)
    : ¬ z < y :=
  not_lt_of_mem_moves h hy hz

protected theorem neg {x : IGame} (hx : IsUndominated x) : IsUndominated (-x) := by
  rw [isUndominated_def]
  simp_rw [forall_mem_moves_neg]
  refine fun p y hy ↦ ⟨.neg (.of_mem_moves hy hx), fun z hz ↦ ?_⟩
  simpa using hx.not_lt_of_mem_moves hy hz
termination_by x
decreasing_by igame_wf

@[simp]
theorem neg_iff {x : IGame} : IsUndominated (-x) ↔ IsUndominated x :=
  ⟨by simpa using IsUndominated.neg (x := -x), .neg⟩

@[simp]
protected theorem natCast (n : ℕ) : IsUndominated n := by
  rw [isUndominated_def]
  intro p y hy
  obtain ⟨m, hm, rfl⟩ := eq_natCast_of_mem_moves_natCast hy
  refine ⟨.natCast m, fun z hz ↦ ?_⟩
  rw [subsingleton_moves_natCast hy hz]
  cases p <;> exact lt_irrefl z

@[simp]
protected theorem intCast (n : ℤ) : IsUndominated n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

@[simp]
protected theorem _root_.IGame.WeaklyImpartial.isUndominated (x : IGame) [WeaklyImpartial x]
    : IsUndominated x := by
  rw [isUndominated_def]
  intro p y hy
  weakly_impartial
  refine ⟨WeaklyImpartial.isUndominated y, fun z hz ↦ ?_⟩
  weakly_impartial
  cases p <;> simp
termination_by x
decreasing_by igame_wf

protected theorem zero : IsUndominated 0 := by simp

@[simp]
protected theorem one : IsUndominated 1 := by simpa using IsUndominated.natCast 1

@[simp]
protected theorem half : IsUndominated half := by
  rw [isUndominated_def]
  simp

protected theorem star : IsUndominated ⋆ := by simp

@[simp]
protected theorem up : IsUndominated ↑ := by
  rw [isUndominated_def]
  simp

@[simp]
protected theorem down : IsUndominated ↓ := by
  rw [isUndominated_def]
  simp

end IsUndominated

/-- Hereditarily undominating a game. This returns garbage values on non-short games. -/
def undominate (x : IGame) : IGame :=
  !{fun p ↦ {y ∈ Set.range fun z : x.moves p ↦ undominate z |
    ∀ z ∈ x.moves p, ¬p.LT y (undominate z)}}
termination_by x
decreasing_by igame_wf

theorem undominate_def' (x : IGame)
    : x.undominate
      = !{fun p ↦ {y ∈ undominate '' x.moves p | ∀ z ∈ x.moves p, ¬p.LT y (undominate z)}} := by
  rw [undominate]
  simp

theorem undominate_def (x : IGame)
    : x.undominate
      = !{{y ∈ undominate '' xᴸ | ∀ z ∈ xᴸ, ¬y < undominate z} |
          {y ∈ undominate '' xᴿ | ∀ z ∈ xᴿ, ¬undominate z < y}} := by
  rw [undominate_def', ofSets_eq_ofSets_cases]

theorem moves_undominate (x : IGame) (p : Player)
    : x.undominate.moves p
      = {y ∈ undominate '' x.moves p | ∀ z ∈ x.moves p, ¬p.LT y (undominate z)} := by
  rw [undominate_def', moves_ofSets]

theorem moves_left_undominate (x : IGame)
    : x.undominateᴸ = {y ∈ undominate '' xᴸ | ∀ z ∈ xᴸ, ¬y < undominate z} :=
  moves_undominate ..

theorem moves_right_undominate (x : IGame)
    : x.undominateᴿ = {y ∈ undominate '' xᴿ | ∀ z ∈ xᴿ, ¬undominate z < y} :=
  moves_undominate ..

@[simp]
theorem forall_mem_moves_undominate {x : IGame} {p : Player} {P : IGame → Prop}
    : (∀ y ∈ x.undominate.moves p, P y)
      ↔ ∀ y ∈ x.moves p, (∀ z ∈ x.moves p, ¬ p.LT y.undominate z.undominate) → P y.undominate := by
  rw [undominate_def']
  simp

@[simp]
theorem exists_mem_moves_undominate {x : IGame} {p : Player} {P : IGame → Prop}
    : (∃ y ∈ x.undominate.moves p, P y)
      ↔ ∃ y ∈ x.moves p, (∀ z ∈ x.moves p, ¬ p.LT y.undominate z.undominate) ∧ P y.undominate := by
  rw [undominate_def']
  aesop

/-- See `undominate_mem_moves_undominate` for a specialization to short games. -/
theorem undominate_mem_moves_undominate'
    {x y : IGame} {p : Player}
    (hy : y ∈ x.moves p) (H : ∀ z ∈ x.moves p, ¬ p.LT y.undominate z.undominate)
    : y.undominate ∈ x.undominate.moves p := by
  rw [undominate_def', moves_ofSets]
  exact ⟨Set.mem_image_of_mem _ hy, H⟩

/-- See `not_lt_of_mem_moves_undominate` for a specialization to short games. -/
theorem not_lt_of_mem_moves_undominate'
    {x y z : IGame} {p : Player} (hy : y ∈ x.undominate.moves p) (hz : z ∈ x.moves p)
    : ¬ p.LT y z.undominate := by
  rw [undominate_def', moves_ofSets] at hy
  obtain ⟨⟨y, hy, rfl⟩, Hy⟩ := hy
  exact Hy _ hz

/-- See `not_lt_of_mem_moves_left_undominate` for a specialization to short games. -/
theorem not_lt_of_mem_moves_left_undominate' {x y z : IGame} (hy : y ∈ x.undominateᴸ) (hz : z ∈ xᴸ)
    : ¬ y < z.undominate :=
  not_lt_of_mem_moves_undominate' hy hz

/-- See `not_lt_of_mem_moves_right_undominate` for a specialization to short games. -/
theorem not_lt_of_mem_moves_right_undominate' {x y z : IGame} (hy : y ∈ x.undominateᴿ) (hz : z ∈ xᴿ)
    : ¬ z.undominate < y :=
  not_lt_of_mem_moves_undominate' hy hz

theorem birthday_undominate_le (x : IGame) : x.undominate.birthday ≤ x.birthday := by
  simp_rw [birthday_le_iff, forall_mem_moves_undominate]
  exact fun p y hy _ ↦ (birthday_undominate_le y).trans_lt <| birthday_lt_of_mem_moves hy
termination_by x
decreasing_by igame_wf

instance {x : IGame} [hx : Short x] : Short (undominate x) := by
  rw [short_iff_birthday_finite] at hx ⊢
  exact (birthday_undominate_le x).trans_lt hx

@[simp]
theorem undominate_neg (x : IGame) : (-x).undominate = -x.undominate := by
  have := fun p ↦ moves_neg p x ▸ Set.image_neg_of_apply_neg_eq_neg fun y _ ↦ undominate_neg y
  rw [undominate_def, undominate_def, neg_ofSets]
  simp_rw [this, moves_neg, Set.mem_neg, Set.forall_neg_mem]
  dsimp
  congr! 7 with y z hz
  · rw [undominate_neg, IGame.lt_neg]
  · rw [undominate_neg, IGame.neg_lt]
termination_by x
decreasing_by igame_wf

theorem undominate_equiv (x : IGame) [Short x] : undominate x ≈ x := by
  refine equiv_of_forall_lf ?_ ?_ (fun y hy hxy ↦ ?_) (fun y hy hxy ↦ ?_)
  · simp_rw [forall_mem_moves_undominate]
    dsimp [Player.LT]
    refine fun y hy _ hyx ↦ ?_
    short
    grw [undominate_equiv] at hyx
    exact left_lf hy hyx
  · simp_rw [forall_mem_moves_undominate]
    dsimp [Player.LT]
    refine fun y hy _ hyx ↦ ?_
    short
    grw [undominate_equiv y] at hyx
    exact lf_right hy hyx
  · obtain ⟨z, ⟨hyz, ⟨hz, hz'⟩⟩⟩ := (Short.finite_moves _ x).exists_le_maximal hy
    short
    have IHz := undominate_equiv z
    refine lf_of_le_left IHz.ge (undominate_mem_moves_undominate' hz fun w hw hzw ↦ ?_)
      (hxy.trans hyz)
    short
    grw [Player.left_lt, IHz, undominate_equiv w] at hzw
    exact hzw.not_ge (hz' hw hzw.le)
  · obtain ⟨z, ⟨hyz, ⟨hz, hz'⟩⟩⟩ := (Short.finite_moves _ x).exists_le_minimal hy
    short
    have IHz := undominate_equiv z
    refine lf_of_right_le IHz.le (undominate_mem_moves_undominate' hz fun w hw hzw ↦ ?_)
      (hyz.trans hxy)
    short
    grw [Player.left_lt, IHz, undominate_equiv w] at hzw
    exact hzw.not_ge (hz' hw hzw.le)
termination_by x
decreasing_by igame_wf

theorem undominate_mem_moves_undominate
    {x y : IGame} {p : Player} [Short x] (hy : y ∈ x.moves p) (H : ∀ z ∈ x.moves p, ¬ p.LT y z)
    : y.undominate ∈ x.undominate.moves p := by
  refine undominate_mem_moves_undominate' hy fun z hz ↦ ?_
  short
  rw [Player.lt_congr (undominate_equiv y) (undominate_equiv z)]
  exact H z hz

theorem not_lt_of_mem_moves_undominate
    {x y z : IGame} {p : Player} [Short x] (hy : y ∈ x.undominate.moves p) (hz : z ∈ x.moves p)
    : ¬ p.LT y z := by
  short
  rw [← Player.lt_congr_right (undominate_equiv z)]
  exact not_lt_of_mem_moves_undominate' hy hz

theorem not_lt_of_mem_moves_left_undominate
    {x y z : IGame} [Short x] (hy : y ∈ x.undominateᴸ) (hz : z ∈ xᴸ)
    : ¬ y < z :=
  not_lt_of_mem_moves_undominate hy hz

theorem not_lt_of_mem_moves_right_undominate
    {x y z : IGame} [Short x] (hy : y ∈ x.undominateᴿ) (hz : z ∈ xᴿ)
    : ¬ z < y :=
  not_lt_of_mem_moves_undominate hy hz

@[simp]
theorem IsUndominated.undominate (x : IGame) : IsUndominated x.undominate := by
  rw [isUndominated_def]
  simp_rw [forall_mem_moves_undominate]
  exact fun p y _ hy => ⟨.undominate y, fun z hz _ ↦ hy z hz⟩
termination_by x
decreasing_by igame_wf

@[simp]
theorem IsUndominated.undominate_eq {x : IGame} (hx : IsUndominated x) : x.undominate = x := by
  ext p y
  rw [undominate_def', moves_ofSets]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, Hy⟩
    rwa [(hx.of_mem_moves hy).undominate_eq]
  · refine fun hy ↦ ⟨⟨y, hy, (hx.of_mem_moves hy).undominate_eq⟩, fun z hz ↦ ?_⟩
    rw [(hx.of_mem_moves hz).undominate_eq]
    exact hx.not_lt_of_mem_moves hy hz
termination_by x
decreasing_by igame_wf

theorem isUndominated_iff_undominate_eq {x : IGame} : IsUndominated x ↔ x.undominate = x := by
  refine ⟨IsUndominated.undominate_eq, fun hx ↦ ?_⟩
  rw [← hx]
  exact .undominate x

/-! ## Unreversing games -/

/--
A hereditarily unreversed game is one where no move is reversible, and such that every
subposition satisfies this same property.
-/
def IsUnreversed (x : IGame) : Prop :=
  ∀ p, ∀ y ∈ x.moves p, IsUnreversed y ∧ ∀ z ∈ y.moves (-p), ¬ p.LE z x
termination_by x
decreasing_by igame_wf

theorem isUnreversed_def {x : IGame}
    : IsUnreversed x ↔ ∀ p, ∀ y ∈ x.moves p, IsUnreversed y ∧ ∀ z ∈ y.moves (-p), ¬ p.LE z x := by
  rw [IsUnreversed]

namespace IsUnreversed

theorem of_mem_moves {x y : IGame} {p : Player} (hy : y ∈ x.moves p) (h : IsUnreversed x)
    : IsUnreversed y := by
  rw [isUnreversed_def] at h
  exact (h p y hy).1

theorem wsubposition {x y : IGame} (hy : WSubposition y x) (h : IsUnreversed x) : IsUnreversed y :=
  forall_wsubposition h hy fun _ _ hx _ ↦ hx.of_mem_moves

theorem subposition {x y : IGame} (hy : Subposition y x) (h : IsUnreversed x) : IsUnreversed y :=
  h.wsubposition hy.wsubposition

theorem lf_of_mem_moves_of_mem_moves
    {x y z : IGame} {p : Player} (h : IsUnreversed x) (hy : y ∈ x.moves p) (hz : z ∈ y.moves (-p))
    : ¬ p.LE z x := by
  rw [isUnreversed_def] at h
  exact (h p y hy).2 z hz

theorem lf_of_mem_moves_left_of_mem_moves_right
    {x y z : IGame} (h : IsUnreversed x) (hy : y ∈ xᴸ) (hz : z ∈ yᴿ)
    : x ⧏ z :=
  lf_of_mem_moves_of_mem_moves h hy hz

theorem lf_of_mem_moves_right_of_mem_moves_left
    {x y z : IGame} (h : IsUnreversed x) (hy : y ∈ xᴿ) (hz : z ∈ yᴸ)
    : z ⧏ x :=
  lf_of_mem_moves_of_mem_moves h hy hz

theorem exists_le_of_equiv
    {x y a : IGame} {p : Player} (h : x ≈ y) (hx : IsUnreversed x) (ha : a ∈ x.moves p)
    : ∃ b ∈ y.moves p, p.LE a b := by
  cases p with
  | left =>
    have ha' := left_lf ha
    grw [h] at ha'
    apply (lf_iff_exists_le.1 ha').resolve_right
    grw [← h]
    push Not
    exact fun b ↦ hx.lf_of_mem_moves_left_of_mem_moves_right ha
  | right =>
    have ha' := lf_right ha
    grw [h] at ha'
    apply (lf_iff_exists_le.1 ha').resolve_left
    grw [← h]
    push Not
    exact fun b ↦ hx.lf_of_mem_moves_right_of_mem_moves_left ha

theorem exists_left_le_of_equiv {x y a : IGame} (h : x ≈ y) (hx : IsUnreversed x) (ha : a ∈ xᴸ)
    : ∃ b ∈ yᴸ, a ≤ b :=
  exists_le_of_equiv h hx ha

theorem exists_right_le_of_equiv {x y a : IGame} (h : x ≈ y) (hx : IsUnreversed x) (ha : a ∈ xᴿ)
    : ∃ b ∈ yᴿ, b ≤ a :=
  exists_le_of_equiv h hx ha

protected theorem neg {x : IGame} (hx : IsUnreversed x) : IsUnreversed (-x) := by
  induction x using IGame.moveRecOn with
  | ind x ih
  rw [isUnreversed_def]
  intro p
  rw [forall_mem_moves_neg]
  refine fun y hy ↦ ⟨ih (-p) y hy (.of_mem_moves hy hx), ?_⟩
  rw [forall_mem_moves_neg]
  intro z hz
  rw [IGame.neg_playerLE_neg_iff, ← Player.neg_le_iff_swap]
  exact hx.lf_of_mem_moves_of_mem_moves hy hz

@[simp]
protected theorem neg_iff {x : IGame} : IsUnreversed (-x) ↔ IsUnreversed x :=
  ⟨fun h => neg_neg x ▸ h.neg, .neg⟩

@[simp]
protected theorem zero : IsUnreversed 0 := by
  rw [isUnreversed_def]
  simp

@[simp]
protected theorem one : IsUnreversed 1 := by
  rw [isUnreversed_def]
  simp

@[simp]
protected theorem half : IsUnreversed ½ := by
  rw [isUnreversed_def]
  simp [IGame.zero_lt_half]

@[simp]
protected theorem natCast (n : ℕ) : IsUnreversed n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [isUnreversed_def, Player.forall, moves_left_natCast_succ']
    simp [ih]

@[simp]
protected theorem intCast (n : ℤ) : IsUnreversed n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

@[simp]
protected theorem star : IsUnreversed ⋆ := by
  rw [isUnreversed_def]
  simp

@[simp]
protected theorem up : IsUnreversed ↑ := by
  rw [isUnreversed_def]
  simp [up_pos.not_ge]

@[simp]
protected theorem down : IsUnreversed ↓ := by
  rw [isUnreversed_def]
  simp [down_neg.not_ge]

@[simp]
theorem _root_.NatOrdinal.isUnreversed_toIGame (o : NatOrdinal) : IsUnreversed o.toIGame := by
  induction o using WellFoundedLT.induction with
  | ind o ih
  rw [isUnreversed_def]
  simp +contextual [ih]

end IsUnreversed

/--
The set of `-p`-moves of `z` which reverse `z` with respect to a `p`-move from `x`.
That is, if player `p` moves from `x` to `z`, then `reverseSet x p z` is the set of
moves `-p` could make as a response that reverse the move from `x` to `z`.
Note that `z` is not necessarily a `p`-option of `x`.
-/
@[expose]
def reverseSet (x : IGame) (p : Player) (z : IGame) : Set IGame := {g | g ∈ z.moves (-p) ∧ p.LE g x}

theorem mem_reverseSet {x : IGame} {p : Player} {z w : IGame}
    : w ∈ reverseSet x p z ↔ w ∈ z.moves (-p) ∧ p.LE w x :=
  .rfl

instance (x : IGame.{u}) (p : Player) (z : IGame.{u}) : Small.{u} (reverseSet x p z) := by
  unfold reverseSet
  infer_instance

open scoped Pointwise in
theorem neg_reverseSet (x : IGame) (p : Player) (z : IGame)
    : - reverseSet x p z = reverseSet (-x) (-p) (-z) := by
  unfold reverseSet
  cases p <;> simp [Set.ext_iff, IGame.neg_le]

theorem reverseSet_congr_left {x y : IGame} (hxy : x ≈ y) (p : Player) (z : IGame)
    : reverseSet x p z = reverseSet y p z := by
  unfold reverseSet
  simp_rw [Player.le_congr_right hxy]

theorem lf_of_reverseSet_eq_empty_of_mem_moves
    {x : IGame} {p : Player} {z : IGame} (hx : reverseSet x p z = ∅)
    {g : IGame} (hg : g ∈ z.moves (-p))
    : ¬ p.LE g x := fun h =>
  Set.eq_empty_iff_forall_notMem.1 hx g ⟨hg, h⟩

theorem IsUnreversed.reverseSet_eq_empty
    {x : IGame} (hx : IsUnreversed x) {p : Player} {z : IGame} (hz : z ∈ x.moves p)
    : reverseSet x p z = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ hy => hx.lf_of_mem_moves_of_mem_moves hz hy.1 hy.2

theorem isUnreversed_of_reverseSet
    {x : IGame}
    (hx : ∀ p, ∀ z ∈ x.moves p, reverseSet x p z = ∅) (ih : ∀ p, ∀ z ∈ x.moves p, IsUnreversed z)
    : IsUnreversed x := by
  rw [isUnreversed_def]
  exact fun p y hy => ⟨ih p y hy, fun z hz => lf_of_reverseSet_eq_empty_of_mem_moves (hx p y hy) hz⟩

-- false positive on `hg` which is referenced in the termination proof
set_option linter.unusedVariables false in
/--
Repeatedly unreverse the move `z` with respect to a `p`-move from `x`.
Treating `z` as a `p`-option of `x`, bypass it if it is reversible, and
then recursively unreverse all the resulting games.
-/
private def unreverse1 (x : IGame) (p : Player) (z : IGame) : Set IGame :=
  open scoped Classical in
  if reverseSet x p z = ∅ then
    {z}
  else
    ⋃ (g) (hg : g ∈ reverseSet x p z) (g') (hg' : g' ∈ g.moves p), unreverse1 x p g'
termination_by z
decreasing_by exact .trans (.of_mem_moves hg') (.of_mem_moves hg.1)

private theorem unreverse1_of_reverseSet_eq_empty
    {x : IGame} {p : Player} {z : IGame} (hx : reverseSet x p z = ∅)
    : unreverse1 x p z = {z} := by
  rw [unreverse1, ite_eq_left hx]

private theorem unreverse1_of_nonempty_reverseSet
    {x : IGame} {p : Player} {z : IGame} (hx : (reverseSet x p z).Nonempty)
    : unreverse1 x p z
      = ⋃ (g) (_ : g ∈ reverseSet x p z) (g') (_ : g' ∈ g.moves p), unreverse1 x p g' := by
  rw [unreverse1, ite_eq_right (Set.ne_empty_iff_nonempty.2 hx)]

private instance (x : IGame.{u}) (p : Player) (z : IGame.{u}) : Small.{u} (unreverse1 x p z) := by
  fun_induction unreverse1 x p z with
  | case1 => infer_instance
  | case2 z _ ih =>
    exact @small_biUnion _ _ (reverseSet x p z) _ _ fun g hg =>
      @small_biUnion _ _ (g.moves p) _ _ (ih g hg)

open scoped Pointwise in
private theorem neg_unreverse1 (x : IGame) (p : Player) (z : IGame)
    : - unreverse1 x p z = unreverse1 (-x) (-p) (-z) := by
  fun_induction unreverse1 x p z with
  | case1 z hx =>
    unfold unreverse1
    rw [← neg_reverseSet, hx]
    simp
  | case2 z hx ih =>
    rw [unreverse1, ← neg_reverseSet]
    simp_rw [Set.neg_eq_empty, ite_eq_right hx]
    simp only [← Set.image_neg_eq_neg, Set.image_iUnion, Set.biUnion_image, moves_neg, neg_neg]
    refine Set.iUnion₂_congr fun g hg => Set.iUnion₂_congr fun g' hg' => ?_
    rw [Set.image_neg_eq_neg, ih g hg g' hg']

private theorem unreverse1_congr_left {x y : IGame} (hxy : x ≈ y) (p : Player) (z : IGame)
    : unreverse1 x p z = unreverse1 y p z := by
  fun_induction unreverse1 x p z with
  | case1 z hx => rw [unreverse1, ← reverseSet_congr_left hxy, ite_eq_left hx]
  | case2 z hx ih =>
    rw [unreverse1, ← reverseSet_congr_left hxy, ite_eq_right hx]
    refine Set.iUnion₂_congr fun g hg => Set.iUnion₂_congr fun g' hg' => ?_
    exact ih g hg g' hg'

private theorem reverseSet_of_mem_unreverse1
    {x : IGame} {p : Player} {z : IGame} {g : IGame} (hg : g ∈ unreverse1 x p z)
    : reverseSet x p g = ∅ := by
  fun_induction unreverse1 x p z with
  | case1 z hx =>
    rw [Set.mem_singleton_iff.1 hg]
    exact hx
  | case2 z hx ih =>
    simp_rw [Set.mem_iUnion₂] at hg
    obtain ⟨g', hg', g'', hg'', hg⟩ := hg
    exact ih g' hg' g'' hg'' hg

private theorem isUnreversed_of_mem_unreverse1
    {x : IGame} {p : Player} {z : IGame} {g : IGame}
    (hz : IsUnreversed z) (hg : g ∈ unreverse1 x p z)
    : IsUnreversed g := by
  fun_induction unreverse1 x p z with
  | case1 z hx =>
    rw [Set.mem_singleton_iff.1 hg]
    exact hz
  | case2 z hx ih =>
    simp_rw [Set.mem_iUnion₂] at hg
    obtain ⟨g', hg', g'', hg'', hg⟩ := hg
    exact ih g' hg' g'' hg'' (hz.subposition (.trans (.of_mem_moves hg'') (.of_mem_moves hg'.1))) hg

private theorem wsubposition_of_mem_unreverse1
    {x : IGame} {p : Player} {z : IGame} {g : IGame} (hg : g ∈ unreverse1 x p z)
    : WSubposition g z := by
  fun_induction unreverse1 x p z with
  | case1 z hx => rw [Set.mem_singleton_iff.1 hg]
  | case2 z hx ih =>
    simp_rw [Set.mem_iUnion₂] at hg
    obtain ⟨g', hg', g'', hg'', hg⟩ := hg
    exact (ih g' hg' g'' hg'' hg).trans (.trans (.of_mem_moves hg'') (.of_mem_moves hg'.1))

private theorem lf_of_mem_reverseSet_of_mem_unreverse1
    {x : IGame} {p : Player} {z : IGame} {g g' c : IGame}
    (hg : g ∈ reverseSet x p z) (hg' : g' ∈ g.moves p) (hc : c ∈ unreverse1 x p g')
    : ¬ p.LE x c := by
  induction z using wellFounded_subposition.induction generalizing g g' with
  | _ z ih
  by_cases! hx : reverseSet x p g' = ∅
  · rw [unreverse1_of_reverseSet_eq_empty hx, Set.mem_singleton_iff] at hc
    rw [hc]
    cases p with
    | left => exact fun h => left_lf hg' (hg.2.trans h)
    | right => exact fun h => lf_right hg' (hg.2.trans h)
  · rw [unreverse1_of_nonempty_reverseSet hx] at hc
    simp_rw [Set.mem_iUnion] at hc
    obtain ⟨g'', hg'', g''', hg''', hc⟩ := hc
    exact ih g' (.trans (.of_mem_moves hg') (.of_mem_moves hg.1)) hg'' hg''' hc

private theorem lf_of_mem_moves_of_mem_unreverse1
    {x : IGame} {p : Player} {z : IGame} {g : IGame}
    (hz : z ∈ x.moves p) (hg : g ∈ unreverse1 x p z)
    : ¬ p.LE x g := by
  by_cases! hx : reverseSet x p z = ∅
  · rw [unreverse1_of_reverseSet_eq_empty hx, Set.mem_singleton_iff] at hg
    rw [hg]
    cases p with
    | left => exact left_lf hz
    | right => exact lf_right hz
  · rw [unreverse1_of_nonempty_reverseSet hx] at hg
    simp_rw [Set.mem_iUnion] at hg
    obtain ⟨g', hg', g'', hg'', hg⟩ := hg
    exact lf_of_mem_reverseSet_of_mem_unreverse1 hg' hg'' hg

private theorem unreverse_equiv_aux_left (x : IGame)
    : x ≈ !{⋃ z : xᴸ, unreverse1 x left z | xᴿ} := by
  apply equiv_of_forall_lf
  · intro z hz
    replace hz : unreverse1 x left z ⊆ ⋃ z : xᴸ, unreverse1 x left z :=
      Set.subset_iUnion (fun z : xᴸ => unreverse1 x left z) ⟨z, hz⟩
    induction z using wellFounded_subposition.induction with
    | _ z ih
    by_cases! hx : reverseSet x left z = ∅
    · apply left_lf
      rw [moves_left_ofSets]
      apply hz
      rw [unreverse1_of_reverseSet_eq_empty hx, Set.mem_singleton_iff]
    · obtain ⟨g, hg⟩ := hx
      refine lf_of_right_le (le_iff_forall_lf.2 ⟨?_, ?_⟩) hg.1
      · intro g' hg'
        refine ih g' (.trans (.of_mem_moves hg') (.of_mem_moves hg.1)) (subset_trans ?_ hz)
        rw [unreverse1_of_nonempty_reverseSet ⟨g, hg⟩]
        exact Set.subset_iUnion₂_of_subset g hg (Set.subset_biUnion_of_mem hg')
      · rw [moves_right_ofSets]
        intro g' hg'
        exact fun h => lf_right hg' (h.trans hg.2)
  · intro z hz
    apply lf_right
    rw [moves_right_ofSets]
    exact hz
  · rw [moves_left_ofSets, Set.forall_mem_iUnion, Subtype.forall]
    exact fun z hz g ↦ lf_of_mem_moves_of_mem_unreverse1 hz
  · rw [moves_right_ofSets]
    exact fun z hz => lf_right hz

open scoped Pointwise in
private theorem unreverse_equiv_aux_right (x : IGame)
    : x ≈ !{xᴸ | ⋃ z : xᴿ, unreverse1 x right z} := by
  rw [← neg_equiv_neg_iff, neg_ofSets, neg_eq]
  simp_rw [← Set.image_neg_eq_neg, Set.image_iUnion,
    Set.image_neg_eq_neg, neg_unreverse1]
  refine (unreverse_equiv_aux_left _).trans (Eq.antisymmRel ?_)
  rw [ofSets_inj, moves_right_ofSets, and_iff_left rfl, Player.neg_right]
  simp_rw [Set.iUnion_coe_set, ← Set.iSup_eq_iUnion]
  apply (Equiv.neg IGame).iSup_congr
  simp [neg_eq]

/--
Recursively repeatedly bypass all reversible options from a game `x`,
so that `unreverse x` hereditarily has no reversible options.
-/
def unreverse (x : IGame) : IGame := !{fun p => ⋃ z : x.moves p, unreverse1 x p (unreverse z)}
termination_by x
decreasing_by igame_wf

@[simp]
theorem unreverse_neg (x : IGame) : unreverse (-x) = - unreverse x := by
  rw [unreverse, unreverse, neg_ofSets']
  simp_rw [Set.neg_iUnion, neg_unreverse1, neg_neg]
  congr! 2 with p
  ext y
  simp_rw [Set.mem_iUnion, Subtype.exists, moves_neg, Set.mem_neg, exists_prop, Set.exists_neg_mem]
  apply exists_congr
  simp_rw [and_congr_right_iff]
  intro z hz
  rw [unreverse_neg]
termination_by x
decreasing_by igame_wf

theorem mem_moves_unreverse_of_reverseSet_eq_empty
    {x : IGame} {p : Player} {z : IGame}
    (hx : z ∈ x.moves p) (hz : reverseSet x p (unreverse z) = ∅)
    : unreverse z ∈ (unreverse x).moves p := by
  rw [unreverse.eq_def x, moves_ofSets]
  apply Set.mem_iUnion_of_mem ⟨z, hx⟩
  rw [unreverse1_of_reverseSet_eq_empty hz]
  simp

mutual

theorem exists_subposition_of_subposition_unreverse
    {x : IGame} {z : IGame} (hz : Subposition z (unreverse x))
    : ∃ w, Subposition w x ∧ unreverse w = z := by
  have ih (w : IGame) (hw : Subposition w x) := @exists_wsubposition_of_wsubposition_unreverse w
  rw [subposition_iff_exists] at hz
  obtain ⟨p, w, hw, hzw⟩ := hz
  rw [unreverse, moves_ofSets, Set.mem_iUnion] at hw
  obtain ⟨y, hw⟩ := hw
  obtain ⟨w, hwy, rfl⟩ := ih y.val (.of_mem_moves y.prop) (wsubposition_of_mem_unreverse1 hw)
  apply ih w (hwy.trans_subposition (.of_mem_moves y.prop)) at hzw
  obtain ⟨z, hzw, rfl⟩ := hzw
  exact ⟨z, (hzw.trans hwy).trans_subposition (.of_mem_moves y.prop), rfl⟩
termination_by (x, 0)

theorem exists_wsubposition_of_wsubposition_unreverse
    {x : IGame} {z : IGame} (hz : WSubposition z (unreverse x))
    : ∃ w, WSubposition w x ∧ unreverse w = z := by
  have ih := @exists_subposition_of_subposition_unreverse x z
  rw [wsubposition_iff_eq_or_subposition] at hz
  rcases hz with rfl | hz
  · exact ⟨x, .rfl, rfl⟩
  · obtain ⟨w, hwx, hwz⟩ := ih hz
    exact ⟨w, hwx.wsubposition, hwz⟩
termination_by (x, 1)

end

theorem exists_subposition_of_mem_moves_unreverse
    {x : IGame} {p : Player} {z : IGame} (hz : z ∈ (unreverse x).moves p)
    : ∃ w, Subposition w x ∧ unreverse w = z :=
  exists_subposition_of_subposition_unreverse (.of_mem_moves hz)

theorem unreverse_equiv (x : IGame) : unreverse x ≈ x := by
  induction x using moveRecOn with
  | ind x ih
  unfold unreverse
  let x' := !{fun p => unreverse '' x.moves p}
  have hx'l := unreverse_equiv_aux_left x'
  have hx'r := hx'l.trans <| unreverse_equiv_aux_right _
  simp_rw [moves_left_ofSets, ← unreverse1_congr_left hx'l] at hx'r
  have hx' : x' ≈ x := by
    unfold x'
    apply equiv_of_exists <;> simpa using fun z hz ↦ ⟨z, hz, ih _ z hz⟩
  simp_rw [unreverse1_congr_left hx'] at hx'r
  refine ((ofSets_eq_ofSets_cases _ _).antisymmRel.trans ?_).trans (hx'r.symm.trans hx')
  unfold x'
  simp

theorem birthday_unreverse_le (x : IGame) : birthday (unreverse x) ≤ birthday x := by
  induction x using moveRecOn with
  | ind x ih
  unfold unreverse
  simp_rw [birthday_le_iff, moves_ofSets, Set.forall_mem_iUnion]
  intro p z g hg
  exact ((birthday_le_of_wsubposition (wsubposition_of_mem_unreverse1 hg)).trans
    (ih p z.val z.prop)).trans_lt (birthday_lt_of_mem_moves z.prop)

instance {x : IGame} [hx : Short x] : Short (unreverse x) := by
  rw [short_iff_birthday_finite] at hx ⊢
  exact (birthday_unreverse_le x).trans_lt hx

theorem reverseSet_of_mem_moves_unreverse
    {x : IGame} {p : Player} {z : IGame} (hz : z ∈ (unreverse x).moves p)
    : reverseSet x p z = ∅ := by
  unfold unreverse at hz
  rw [moves_ofSets, Set.mem_iUnion] at hz
  obtain ⟨⟨g, hg⟩, hz⟩ := hz
  exact reverseSet_of_mem_unreverse1 hz

@[simp]
protected theorem IsUnreversed.unreverse (x : IGame) : IsUnreversed (unreverse x) := by
  induction x using IGame.moveRecOn with
  | ind x ih
  refine isUnreversed_of_reverseSet (fun p z hz => ?_) (fun p => ?_)
  · rw [reverseSet_congr_left (unreverse_equiv x)]
    exact reverseSet_of_mem_moves_unreverse hz
  · unfold unreverse
    rw [moves_ofSets, Set.forall_mem_iUnion]
    intro y z hz
    exact isUnreversed_of_mem_unreverse1 (ih p y.val y.prop) hz

@[simp]
theorem IsUnreversed.unreverse_eq {x : IGame} (hx : IsUnreversed x) : unreverse x = x := by
  induction x using IGame.moveRecOn with
  | ind x ih
  refine IGame.ext fun p => ?_
  unfold unreverse
  rw [moves_ofSets]
  refine (Set.iUnion_congr fun y => ?_).trans (Set.iUnion_of_singleton_coe _)
  rw [ih p y.val y.prop (.of_mem_moves y.prop hx)]
  apply unreverse1_of_reverseSet_eq_empty
  exact hx.reverseSet_eq_empty y.prop

theorem isUnreversed_iff_unreverse_eq {x : IGame} : IsUnreversed x ↔ unreverse x = x := by
  refine ⟨IsUnreversed.unreverse_eq, fun hx ↦ ?_⟩
  rw [← hx]
  exact .unreverse x

protected instance WeaklyImpartial.unreverse (x : IGame) [WeaklyImpartial x]
    : WeaklyImpartial (unreverse x) := by
  refine .mk ?_ fun p y hy ↦ ?_
  · grw [unreverse_equiv, NegSelfEquiv.neg_equiv]
  · rw [IGame.unreverse, moves_ofSets, Set.mem_iUnion] at hy
    obtain ⟨⟨z, hz⟩, hz'⟩ := hy
    rw [← (isUnreversed_of_mem_unreverse1 (.unreverse _) hz').unreverse_eq]
    weakly_impartial
    have := WeaklyImpartial.unreverse z
    have hyz := wsubposition_of_mem_unreverse1 hz'
    weakly_impartial
    exact WeaklyImpartial.unreverse y
termination_by x.birthday
decreasing_by
  · exact birthday_lt_of_mem_moves hz
  · grw [birthday_le_of_wsubposition hyz, birthday_unreverse_le]
    exact birthday_lt_of_mem_moves hz

protected instance Impartial.unreverse (x : IGame) [Impartial x] : Impartial (unreverse x) := by
  refine .mk ?_ fun p y hy ↦ ?_
  · conv_lhs => rw [← neg_eq x, unreverse_neg, neg_neg]
  · rw [IGame.unreverse, moves_ofSets, Set.mem_iUnion] at hy
    obtain ⟨⟨z, hz⟩, hz'⟩ := hy
    rw [← (isUnreversed_of_mem_unreverse1 (.unreverse _) hz').unreverse_eq]
    impartial
    have := Impartial.unreverse z
    have hyz := wsubposition_of_mem_unreverse1 hz'
    have := Impartial.wsubposition hyz
    exact Impartial.unreverse y
termination_by x.birthday
decreasing_by
  · exact birthday_lt_of_mem_moves hz
  · grw [birthday_le_of_wsubposition hyz, birthday_unreverse_le]
    exact birthday_lt_of_mem_moves hz

theorem IsUnreversed.undominate {x : IGame} [Short x] (hx : IsUnreversed x)
    : IsUnreversed (undominate x) := by
  rw [isUnreversed_def]
  simp_rw [forall_mem_moves_undominate]
  intro p y hy hy'
  short
  refine ⟨.undominate (hx.of_mem_moves hy), fun z hz hz' ↦ ?_⟩
  short
  rw [Player.le_congr (undominate_equiv z) (undominate_equiv x)]
  exact hx.lf_of_mem_moves_of_mem_moves hy hz
termination_by x
decreasing_by igame_wf

/-! ### Canonical games -/

/--
A game is said to be in canonical form when it is both `IsUndominated` and `IsUnreversed`. Every
game is equivalent to at most one canonical game. Particularly, all short games have a canonical
form.

Note that this predicate is unrelated to the canonical forms of surreal games.
-/
structure IsCanonical (x : IGame) : Prop where
  /-- A canonical game is hereditarily undominated. -/
  isUndominated : IsUndominated x
  /-- A canonical game is hereditarily unreversed. -/
  isUnreversed : IsUnreversed x

namespace IsCanonical

theorem of_mem_moves {x y : IGame} {p : Player} (hy : y ∈ x.moves p) (h : IsCanonical x)
    : IsCanonical y :=
  ⟨h.isUndominated.of_mem_moves hy, h.isUnreversed.of_mem_moves hy⟩

theorem wsubposition {x y : IGame} (hy : WSubposition y x) (h : IsCanonical x) : IsCanonical y :=
  forall_wsubposition h hy fun _ _ hx _ ↦ hx.of_mem_moves

theorem subposition {x y : IGame} (hy : Subposition y x) (h : IsCanonical x) : IsCanonical y :=
  h.wsubposition hy.wsubposition

protected theorem neg {x : IGame} (hx : IsCanonical x) : IsCanonical (-x) :=
  ⟨hx.isUndominated.neg, hx.isUnreversed.neg⟩

@[simp]
theorem neg_iff {x : IGame} : IsCanonical (-x) ↔ IsCanonical x :=
  ⟨by simpa using IsCanonical.neg (x := -x), .neg⟩

@[simp]
protected theorem zero : IsCanonical 0 := ⟨by simp, by simp⟩
@[simp]
protected theorem one : IsCanonical 1 := ⟨by simp, by simp⟩
@[simp]
protected theorem half : IsCanonical ½ := ⟨by simp, by simp⟩
@[simp]
protected theorem natCast (n : ℕ) : IsCanonical n := ⟨by simp, by simp⟩
@[simp]
protected theorem intCast (n : ℤ) : IsCanonical n := ⟨by simp, by simp⟩
@[simp]
protected theorem star : IsCanonical ⋆ := ⟨by simp, by simp⟩
@[simp]
protected theorem up : IsCanonical ↑ := ⟨by simp, by simp⟩
@[simp]
protected theorem down : IsCanonical ↓ := ⟨by simp, by simp⟩

theorem exists_equiv_of_mem_moves
    {x y a : IGame} {p : Player}
    (h : x ≈ y) (hx : IsCanonical x) (hy : IsUnreversed y) (ha : a ∈ x.moves p)
    : ∃ b ∈ y.moves p, a ≈ b := by
  obtain ⟨b, hb, hab⟩ := hx.isUnreversed.exists_le_of_equiv h ha
  obtain ⟨a', ha', hba'⟩ := hy.exists_le_of_equiv h.symm hb
  have haa' :=
    (hab.trans hba').lt_or_equiv.resolve_left <| hx.isUndominated.not_lt_of_mem_moves ha ha'
  rw [← Player.le_congr_right haa'] at hba'
  exact ⟨b, hb, hab.equiv_of_ge hba'⟩

private theorem birthday_le' {x y : IGame} (h : x ≈ y) (hx : IsCanonical x) (hy : IsUnreversed y)
    : x.birthday ≤ y.birthday := by
  rw [birthday_le_iff]
  intro p a hax
  obtain ⟨b, hby, hab⟩ := exists_equiv_of_mem_moves h hx hy hax
  grw [birthday_le' hab (hx.of_mem_moves hax) (hy.of_mem_moves hby)]
  exact birthday_lt_of_mem_moves hby
termination_by x
decreasing_by igame_wf

/-- Canonical games minimize the birthday in their equivalence class. -/
theorem birthday_le {x y : IGame} (h : x ≈ y) (hx : IsCanonical x) : x.birthday ≤ y.birthday := by
  grw [← birthday_unreverse_le y]
  refine birthday_le' ?_ hx (.unreverse y)
  grw [h, unreverse_equiv]

@[simp]
theorem gameBirthday_eq {x : IGame} (hx : IsCanonical x) : Game.birthday (.mk x) = x.birthday := by
  apply (Game.birthday_mk_le x).antisymm
  obtain ⟨y, hy, hy'⟩ := Game.birthday_eq_iGameBirthday (.mk x)
  rw [← hy']
  exact hx.birthday_le (Game.mk_eq_mk.1 hy).symm

/--
Every equivalence class has at most one canonical representative.

For short games, there is always exactly one canonical representative. For long games, there may be
zero. For instance, `ω` is not equivalent to an undominated game, and as such has no canonical form.
-/
protected theorem congr {x y : IGame} (h : x ≈ y) (hx : IsCanonical x) (hy : IsCanonical y)
    : x = y := by
  ext p a
  refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
  · obtain ⟨b, hb, hab⟩ := exists_equiv_of_mem_moves h hx hy.isUnreversed ha
    rwa [(hx.of_mem_moves ha).congr hab (hy.of_mem_moves hb)]
  · obtain ⟨b, hb, hab⟩ := exists_equiv_of_mem_moves h.symm hy hx.isUnreversed ha
    rwa [← (hx.of_mem_moves hb).congr hab.symm (hy.of_mem_moves ha)]
termination_by x
decreasing_by igame_wf

end IsCanonical

/-- An explicit canonical form for a short game. -/
theorem Short.isCanonical_undominate_unreverse (x : IGame) [Short x]
    : IsCanonical (undominate (unreverse x)) where
  isUndominated := .undominate _
  isUnreversed := .undominate (.unreverse _)

/-- An explicit canonical form for a weakly impartial game. -/
theorem WeaklyImpartial.isCanonical_unreverse (x : IGame) [WeaklyImpartial x]
    : IsCanonical (unreverse x) where
  isUndominated := WeaklyImpartial.isUndominated _
  isUnreversed := .unreverse _

end IGame
end

/-
Copyright (c) 2025 Yuyang Zhao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuyang Zhao
-/
module

public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Logic.Small.Defs
public import Mathlib.Order.Antisymmetrization

import Mathlib.Tactic.DeriveFintype -- shake: keep

/-!
# Type of players

This file implements the two-element type of players (`Left`, `Right`), alongside other basic
notational machinery to be used within game theory.
-/

@[expose] public section

universe u

/-! ## Players -/

/-- Either the Left or Right player. -/
@[aesop safe cases, grind cases]
inductive Player where
  /-- The Left player. -/
  | left  : Player
  /-- The Right player. -/
  | right : Player
deriving DecidableEq, Inhabited, Fintype

namespace Player

theorem left_ne_right : left ≠ right := Player.noConfusion
theorem right_ne_left : right ≠ left := Player.noConfusion

/-- Specify a function `Player → α` from its two outputs. -/
@[simp]
abbrev cases {α : Sort*} (l r : α) : Player → α
  | left => l
  | right => r

lemma apply_cases {α β : Sort*} (f : α → β) (l r : α) (p : Player) :
    f (cases l r p) = cases (f l) (f r) p := by
  cases p <;> rfl

@[simp]
theorem cases_inj {α : Sort*} {l₁ r₁ l₂ r₂ : α} :
    cases l₁ r₁ = cases l₂ r₂ ↔ l₁ = l₂ ∧ r₁ = r₂ :=
  ⟨fun h ↦ ⟨congr($h left), congr($h right)⟩, fun ⟨hl, hr⟩ ↦ hl ▸ hr ▸ rfl⟩

theorem const_of_left_eq_right {α : Sort*} {f : Player → α} (hf : f left = f right) :
    ∀ p q, f p = f q
  | left, left | right, right => rfl
  | left, right => hf
  | right, left => hf.symm

theorem const_of_left_eq_right' {f : Player → Prop} (hf : f left ↔ f right) (p q) : f p ↔ f q :=
  (const_of_left_eq_right hf.eq ..).to_iff

@[simp]
protected lemma «forall» {p : Player → Prop} :
    (∀ x, p x) ↔ p left ∧ p right :=
  ⟨fun h ↦ ⟨h left, h right⟩, fun ⟨hl, hr⟩ ↦ fun | left => hl | right => hr⟩

@[simp]
protected lemma «exists» {p : Player → Prop} :
    (∃ x, p x) ↔ p left ∨ p right :=
  ⟨fun | ⟨left, h⟩ => .inl h | ⟨right, h⟩ => .inr h, fun | .inl h | .inr h => ⟨_, h⟩⟩

theorem univ_eq : Set.univ = {left, right} := Set.ext (by simp)

theorem range_eq {α : Type*} (f : Player → α) : Set.range f = {f left, f right} := by
  rw [← Set.image_univ, univ_eq, Set.image_pair]

@[simp]
theorem range_cases {α : Type*} (l r : α) : Set.range (Player.cases l r) = {l, r} :=
  Player.range_eq _

instance : Neg Player where
  neg := cases right left

@[simp, grind =] lemma neg_left : -left = right := rfl
@[simp, grind =] lemma neg_right : -right = left := rfl
@[simp] theorem eq_neg : ∀ {p q : Player}, p = -q ↔ p ≠ q := by decide
@[simp] theorem neg_eq : ∀ {p q : Player}, -p = q ↔ p ≠ q := by decide
theorem ne_neg : ∀ {p q : Player}, p ≠ -q ↔ p = q := by decide
theorem neg_ne : ∀ {p q : Player}, -p ≠ q ↔ p = q := by decide
theorem neg_ne_self : ∀ (p : Player), -p ≠ p := by decide
theorem self_ne_neg : ∀ (p : Player), p ≠ -p := by decide

instance : InvolutiveNeg Player where
  neg_neg := by decide

theorem compl_singleton (p : Player) : ({p} : Set Player)ᶜ = {-p} := by grind

/--
The multiplication of `Player`s is used to state the lemmas about the multiplication of
combinatorial games, such as `IGame.mulOption_mem_moves_mul`.
-/
instance : Mul Player where mul
  | left, p => p
  | right, p => -p

@[simp, grind =] lemma left_mul (p : Player) : left * p = p := rfl
@[simp, grind =] lemma right_mul (p : Player) : right * p = -p := rfl
@[simp, grind =] lemma mul_left : ∀ p, p * left = p := by decide
@[simp, grind =] lemma mul_right : ∀ p, p * right = -p := by decide
@[simp, grind =] lemma mul_self : ∀ p, p * p = left := by decide

instance : HasDistribNeg Player where
  neg_mul := by decide
  mul_neg := by decide

instance : CommGroup Player where
  one := left
  inv := id
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

@[simp, grind =] lemma one_eq_left : 1 = left := rfl
@[simp, grind =] lemma inv_eq_self (p : Player) : p⁻¹ = p := rfl

section LE
variable {α : Type*}

/-- A predicate for `x ≤ y` or `y ≤ x`, according to the player. -/
protected abbrev LE [LE α] (p : Player) (x y : α) : Prop := p.cases (x ≤ y) (y ≤ x)

theorem left_le [LE α] {x y : α} : left.LE x y ↔ x ≤ y := .rfl
theorem right_le [LE α] {x y : α} : right.LE x y ↔ y ≤ x := .rfl

@[simp, refl] theorem le_refl [Preorder α] (p : Player) (x : α) : p.LE x x := by cases p <;> rfl
theorem le_rfl [Preorder α] {p : Player} {x : α} : p.LE x x := le_refl ..

@[gcongr]
theorem le_congr_left [Preorder α] {p : Player} {x₁ x₂ y : α} (h : AntisymmRel (· ≤ ·) x₁ x₂) :
    p.LE x₁ y ↔ p.LE x₂ y := by
  cases p with
  | left => rw [Player.left_le, h.le_congr_left]
  | right => rw [Player.right_le, h.le_congr_right]

@[gcongr]
theorem le_congr_right [Preorder α] {p : Player} {x y₁ y₂ : α} (h : AntisymmRel (· ≤ ·) y₁ y₂) :
    p.LE x y₁ ↔ p.LE x y₂ := by
  cases p with
  | left => rw [Player.left_le, h.le_congr_right]
  | right => rw [Player.right_le, h.le_congr_left]

theorem le_congr [Preorder α] {p : Player} {x₁ x₂ y₁ y₂ : α}
    (hx : AntisymmRel (· ≤ ·) x₁ x₂) (hy : AntisymmRel (· ≤ ·) y₁ y₂) :
    p.LE x₁ y₁ ↔ p.LE x₂ y₂ := by
  rw [p.le_congr_left hx, p.le_congr_right hy]

@[simp]
theorem neg_le_iff_swap [LE α] {p : Player} {x y : α} : (-p).LE x y ↔ p.LE y x := by
  cases p <;> rfl

/-- A predicate for `x < y` or `y < x`, according to the player. -/
protected abbrev LT [LT α] (p : Player) (x y : α) : Prop := p.cases (x < y) (y < x)

theorem left_lt [LT α] {x y : α} : left.LT x y ↔ x < y := .rfl
theorem right_lt [LT α] {x y : α} : right.LT x y ↔ y < x := .rfl

protected theorem le_of_lt [Preorder α] {p : Player} {x y : α} (h : p.LT x y) : p.LE x y := by
  cases p <;> exact h.le

protected alias LT.le := Player.le_of_lt

@[simp]
protected theorem lt_irrefl [Preorder α] {p : Player} {x : α} : ¬p.LT x x := by
  cases p <;> exact lt_irrefl x

@[gcongr]
theorem lt_congr_left [Preorder α] {p : Player} {x₁ x₂ y : α} (h : AntisymmRel (· ≤ ·) x₁ x₂) :
    p.LT x₁ y ↔ p.LT x₂ y := by
  cases p with
  | left => rw [Player.left_lt, h.lt_congr_left]
  | right => rw [Player.right_lt, h.lt_congr_right]

@[gcongr]
theorem lt_congr_right [Preorder α] {p : Player} {x y₁ y₂ : α} (h : AntisymmRel (· ≤ ·) y₁ y₂) :
    p.LT x y₁ ↔ p.LT x y₂ := by
  cases p with
  | left => rw [Player.left_lt, h.lt_congr_right]
  | right => rw [Player.right_lt, h.lt_congr_left]

theorem lt_congr [Preorder α] {p : Player} {x₁ x₂ y₁ y₂ : α}
    (hx : AntisymmRel (· ≤ ·) x₁ x₂) (hy : AntisymmRel (· ≤ ·) y₁ y₂) :
    p.LT x₁ y₁ ↔ p.LT x₂ y₂ := by
  rw [p.lt_congr_left hx, p.lt_congr_right hy]

@[simp]
theorem neg_lt_iff_swap [LT α] {p : Player} {x y : α} : (-p).LT x y ↔ p.LT y x := by
  cases p <;> rfl

protected theorem lt_iff_le_and_ne [PartialOrder α] {p : Player} {x y : α} :
    p.LT x y ↔ p.LE x y ∧ x ≠ y := by
  cases p with
  | left => exact lt_iff_le_and_ne
  | right => exact lt_iff_le_and_ne'

protected theorem le_iff_lt_or_eq [PartialOrder α] {p : Player} {x y : α} :
    p.LE x y ↔ p.LT x y ∨ x = y := by
  cases p with
  | left => exact le_iff_lt_or_eq
  | right => exact le_iff_lt_or_eq'

@[simp, push]
protected theorem not_le [LinearOrder α] {p : Player} {x y : α} : ¬ p.LE x y ↔ p.LT y x := by
  cases p <;> simp

@[simp, push]
protected theorem not_lt [LinearOrder α] {p : Player} {x y : α} : ¬ p.LT x y ↔ p.LE y x := by
  cases p <;> simp

protected theorem le_imp_le_iff_lt_imp_lt [LinearOrder α] {p : Player} {a b c d : α} :
    (p.LE a b → p.LE c d) ↔ (p.LT d c → p.LT b a) := by
  cases p <;> exact le_imp_le_iff_lt_imp_lt

theorem forall_le_imp_le_iff_lt_imp_lt [LinearOrder α] {a b c d : α} :
    (∀ p : Player, p.LE a b → p.LE c d) ↔ (∀ p : Player, p.LT c d → p.LT a b) := by
  simp_rw [Player.forall]
  rw [Player.le_imp_le_iff_lt_imp_lt, Player.le_imp_le_iff_lt_imp_lt, and_comm]

protected theorem le_iff_le_iff_lt_iff_lt [LinearOrder α] {p : Player} {a b c d : α} :
    (p.LE a b ↔ p.LE c d) ↔ (p.LT b a ↔ p.LT d c) := by
  cases p <;> exact le_iff_le_iff_lt_iff_lt

theorem forall_le_iff_le_iff_lt_iff_lt [LinearOrder α] {a b c d : α} :
    (∀ p : Player, p.LE a b ↔ p.LE c d) ↔ (∀ p : Player, p.LT a b ↔ p.LT c d) := by
  simp_rw [Player.forall]
  rw [Player.le_iff_le_iff_lt_iff_lt, Player.le_iff_le_iff_lt_iff_lt, and_comm]

end LE

end Player

/-! ## Outcomes -/

/-- The three possible outcomes of a game.

We register a linear order, with `⊤ = win` and `⊥ = loss`. -/
inductive Outcome : Type
  /-- A given player loses in perfect play. -/
  | loss
  /-- A given player draws in perfect play. -/
  | draw
  /-- A given player wins in perfect play. -/
  | win
deriving DecidableEq, Fintype, Inhabited

namespace Outcome

/-- An auxiliary definition for the {name}`LinearOrder` instance on {name}`Outcome`. -/
private def toNat : Outcome → ℕ
  | loss => 0
  | draw => 1
  | win => 2

@[no_expose]
instance : LinearOrder Outcome :=
  LinearOrder.lift' toNat (by decide)

@[simp] theorem loss_le : ∀ x, loss ≤ x := by decide
@[simp] theorem le_win : ∀ x, x ≤ win := by decide

instance : BoundedOrder Outcome where
  bot := loss
  top := win
  bot_le := loss_le
  le_top := le_win

@[simp] theorem bot_eq_loss : ⊥ = loss := rfl
@[simp] theorem top_eq_win : ⊤ = win := rfl

end Outcome

open Player

/-! ## OfSets -/

/--
Type class for the `ofSets` operation.
Used to implement the `!{st}` and `!{s | t}` syntax.
-/
class OfSets (α : Type (u + 1)) (Valid : outParam ((Player → Set α) → Prop)) where
  /-- Construct a combinatorial game from its left and right sets. -/
  ofSets (st : Player → Set α) (h : Valid st) [Small.{u} (st left)] [Small.{u} (st right)] : α
export OfSets (ofSets)

@[inherit_doc OfSets.ofSets]
macro "!{" st:term "}'" h:term:max : term => `(OfSets.ofSets $st $h)

@[inherit_doc OfSets.ofSets]
macro "!{" s:term " | " t:term "}'" h:term:max : term => `(!{Player.cases $s $t}'$h)

/-- A tactic which attempts to automatically solve goals which appear on `OfSets`. -/
macro "of_sets_tactic" : tactic =>
  `(tactic| first
    | done
    | trivial
    | assumption
    | grind
    | fail "failed to prove sets are valid, try to use `!{st}'h` notation instead, \
where `h` is a proof that sets are valid"
   )

@[inherit_doc OfSets.ofSets]
macro:max "!{" st:term "}" : term => `(!{$st}'(by of_sets_tactic))

@[inherit_doc OfSets.ofSets]
macro:max "!{" s:term " | " t:term "}" : term => `(!{$s | $t}'(by of_sets_tactic))

recommended_spelling "ofSets" for "!{st}'h" in [ofSets, «term!{_}'_»]
recommended_spelling "ofSets" for "!{s | t}'h" in [ofSets, «term!{_|_}'_»]
recommended_spelling "ofSets" for "!{st}" in [ofSets, «term!{_}»]
recommended_spelling "ofSets" for "!{s | t}" in [ofSets, «term!{_|_}»]

open Lean PrettyPrinter Delaborator SubExpr in
/-- Delaborates `ofSets (Player.cases s t)` to `!{s | t}` and `ofSets st` to `!{st}`. -/
@[app_delab OfSets.ofSets]
meta def delabOfSets : Delab := do
  let e ← getExpr
  guard <| e.isAppOfArity' ``OfSets.ofSets 7
  withNaryArg 3 do
    let e ← getExpr
    if e.isAppOfArity' ``Player.cases 3 then
      let s ← withNaryArg 1 delab
      let t ← withNaryArg 2 delab
      `(!{$s | $t})
    else
      let st ← delab
      `(!{$st})

instance {α : Type*} (s t : Set α) [Small.{u} s] [Small.{u} t] :
    ∀ p, Small.{u} (Player.cases s t p :) := by
  simp_all

theorem ofSets_eq_ofSets_cases {α} {Valid : (Player → Set α) → Prop} [OfSets α Valid]
    (st : Player → Set α) (h : Valid st) [∀ p, Small (st p)] :
    !{st} = !{st left | st right}'(by convert h; ext; grind) := by
  congr; ext1 p; cases p <;> rfl

end

/-
Copyright (c) 2019 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Kim Morrison, Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Game.Birthday

import Mathlib.Data.Int.Cast.Lemmas

/-!
# Surreal numbers

The basic theory of surreal numbers, built on top of the theory of combinatorial (pre-)games. A
surreal number is defined as an equivalence class of numeric games.

Surreal numbers inherit the relations `≤` and `<` from games, and these relations satisfy the axioms
of a linear order. In fact, the surreals form a complete ordered field, containing a copy of the
reals, and much else besides!

## Algebraic operations

In this file, we show that the surreals form a linear ordered commutative group.

In `CombinatorialGames.Surreal.Multiplication`, we define multiplication and show that the surreals
form a linear ordered commutative ring. In `CombinatorialGames.Surreal.Division` we further show the
surreals are a field.
-/

universe u

@[expose] public noncomputable section

/-! ### Simplicity theorem -/

namespace IGame

/-- `x` fits within `y` when `z ⧏ x` for every `z ∈ yᴸ`, and `x ⧏ z` for every `z ∈ yᴿ`.

The simplicity theorem states that if a game fits a numeric game, but none of its options do, then
the games are equivalent. In particular, a numeric game is equivalent to the game of the least
birthday that fits in it. -/
def Fits (x y : IGame) : Prop :=
  ∀ p, ∀ z ∈ y.moves p, ¬p.LE x z

theorem fits_def {x y : IGame} : Fits x y ↔ (∀ z ∈ yᴸ, z ⧏ x) ∧ (∀ z ∈ yᴿ, x ⧏ z) := by
  simp [Fits]

theorem not_fits_iff' {x y : IGame} : ¬ Fits x y ↔ ∃ p, ∃ z ∈ y.moves p, p.LE x z := by
  rw [Fits]; push Not; rfl

theorem not_fits_iff {x y : IGame} : ¬ Fits x y ↔ (∃ z ∈ yᴸ, x ≤ z) ∨ (∃ z ∈ yᴿ, z ≤ x) := by
  simp [not_fits_iff']

theorem fits_of_equiv {x y : IGame} (h : x ≈ y) : Fits x y := by
  rw [fits_def]
  exact ⟨fun _ hz ↦ mt h.ge.trans (left_lf hz), fun _ hz ↦ mt h.le.trans' (lf_right hz)⟩

alias AntisymmRel.Fits := fits_of_equiv

theorem Fits.refl (x : IGame) : x.Fits x :=
  fits_of_equiv .rfl

instance : Std.Refl Fits where
  refl := Fits.refl

theorem Fits.antisymm {x y : IGame} (h₁ : Fits x y) (h₂ : Fits y x) : x ≈ y := by
  rw [AntisymmRel, le_iff_forall_lf, le_iff_forall_lf]
  exact ⟨⟨h₂ left, h₁ right⟩, ⟨h₁ left, h₂ right⟩⟩

@[simp]
theorem fits_neg_iff {x y : IGame} : Fits (-x) (-y) ↔ Fits x y := by
  simp [Fits, and_comm]

alias ⟨_, Fits.neg⟩ := fits_neg_iff

theorem Fits.congr {x y z : IGame} (h : x ≈ y) (hx : x.Fits z) : y.Fits z := by
  intro p w hw
  rw [← Player.le_congr_left h]
  exact hx p w hw
  
theorem fits_congr {x y z : IGame} (h : x ≈ y) : x.Fits z ↔ y.Fits z :=
  ⟨.congr h, .congr h.symm⟩

/-- A variant of the **simplicity theorem** with hypotheses that are easier to show. -/
theorem Fits.equiv_of_forall_mem_moves {x y : IGame} (hx : x.Fits y)
    (H : ∀ p, ∀ z ∈ x.moves p, ∃ w ∈ y.moves p, p.LE z w) : x ≈ y :=
  ⟨le_of_forall_mem_moves_right_lf (hx right) (H left),
    le_of_forall_mem_moves_left_lf (hx left) (H right)⟩

/-- A variant of the **simplicity theorem** which replaces one of the games by another whose moves
are easier to enumerate. -/
theorem Fits.equiv_of_forall_mem_moves_of_equiv {x y : IGame} (a : IGame) (h : x ≈ a)
    (hx : x.Fits y) (H : ∀ p, ∀ z ∈ a.moves p, ∃ w ∈ y.moves p, p.LE z w) : x ≈ y :=
  h.trans <| Fits.equiv_of_forall_mem_moves (hx.congr h) H

/-- A variant of the **simplicity theorem**: if a numeric game `x` fits within a game `y`, but none
of its options do, then `x ≈ y`.

Note that under most circumstances, `Fits.equiv_of_forall_mem_moves` is easier to use. -/
theorem Fits.equiv_of_forall_not_fits {x y : IGame} [Numeric x] (hx : x.Fits y)
    (h : ∀ p, ∀ z ∈ x.moves p, ¬ z.Fits y) : x ≈ y := by
  simp_rw [not_fits_iff] at h
  apply hx.equiv_of_forall_mem_moves
  rw [Player.forall]
  constructor
  · refine fun z hz ↦ (h _ z hz).resolve_right ?_
    rintro ⟨w, hw, hwz⟩
    exact hx _ w hw <| hwz.trans (Numeric.left_lt hz).le
  · refine fun z hz ↦ (h _ z hz).resolve_left ?_
    rintro ⟨w, hw, hwz⟩
    exact hx _ w hw <| (Numeric.lt_right hz).le.trans hwz

/-- A variant of the **simplicity theorem**: if `x` is the numeric game with the least birthday that
fits within `y`, then `x ≈ y`. -/
theorem Fits.equiv_of_forall_birthday_le {x y : IGame} [Numeric x] (hx : x.Fits y)
    (H : ∀ z, Numeric z → z.Fits y → x.birthday ≤ z.birthday) : x ≈ y :=
  hx.equiv_of_forall_not_fits
    fun _ z hz h ↦ (birthday_lt_of_mem_moves hz).not_ge <| H z (.of_mem_moves hz) h

/--
If `x` is a numeric game fitting within `y`, then `y` is equivalent to some subposition of `x`.
-/
theorem Fits.exists_wsubposition_equiv {x y : IGame} [Numeric x] (hx : x.Fits y) :
    ∃ z, WSubposition z x ∧ z ≈ y := by
  induction x using moveRecOn generalizing ‹Numeric x› with | ind x ih
  by_cases! hm : ∀ p, ∀ z ∈ x.moves p, ¬z.Fits y
  · exact ⟨x, .rfl, hx.equiv_of_forall_not_fits hm⟩
  obtain ⟨p, z, hzx, hz⟩ := hm
  numeric
  obtain ⟨w, hwz, hw⟩ := ih p z hzx hz
  exact ⟨w, hwz.trans (.of_mem_moves hzx), hw⟩

/-- A specialization of the simplicity theorem to `0`. -/
@[simp]
theorem fits_zero_iff_equiv {x : IGame} : Fits 0 x ↔ x ≈ 0 :=
  ⟨fun hx ↦ (hx.equiv_of_forall_not_fits <| by simp).symm, fun h ↦ fits_of_equiv h.symm⟩

/-- A specialization of the simplicity theorem to `1`. -/
theorem equiv_one_of_fits {x : IGame} (hx : Fits 1 x) (h : ¬ x ≈ 0) : x ≈ 1 := by
  apply (hx.equiv_of_forall_not_fits _).symm
  simpa

end IGame

/-! ### Surreal numbers -/

open IGame

/-- The type of surreal numbers. These are the numeric games quotiented by the antisymmetrization
relation `x ≈ y ↔ x ≤ y ∧ y ≤ x`. In the quotient, the order becomes a total order. -/
def Surreal : Type (u + 1) :=
  Antisymmetrization (Subtype Numeric) (· ≤ ·)

namespace Surreal

/-- The quotient map from the subtype of numeric `IGame`s into `Game`. -/
def mk (x : IGame) [h : Numeric x] : Surreal := Quotient.mk _ ⟨x, h⟩
theorem mk_eq_mk {x y : IGame} [Numeric x] [Numeric y] : mk x = mk y ↔ x ≈ y := Quotient.eq

alias ⟨_, mk_eq⟩ := mk_eq_mk

/-- An alternate version of `mk_eq_mk` which takes the numeric hypotheses as implicit arguments.
Useful for rewriting. -/
theorem mk_eq_mk' {x y : IGame} {_ : Numeric x} {_ : Numeric y} : mk x = mk y ↔ x ≈ y := mk_eq_mk

@[cases_eliminator]
theorem ind {motive : Surreal → Prop} (mk : ∀ y [Numeric y], motive (mk y)) (x : Surreal) :
    motive x := Quotient.ind (fun h ↦ @mk _ h.prop) x

/-- Choose an element of the equivalence class using the axiom of choice. -/
@[no_expose] def out (x : Surreal) : IGame := (Quotient.out x).val
@[simp] instance (x : Surreal) : Numeric x.out := (Quotient.out x).prop
@[simp] theorem out_eq (x : Surreal) : mk x.out = x := Quotient.out_eq x

theorem mk_out_equiv (x : IGame) [h : Numeric x] : (mk x).out ≈ x :=
  Quotient.mk_out (s := AntisymmRel.setoid (Subtype _) (· ≤ ·)) ⟨x, h⟩

theorem equiv_mk_out (x : IGame) [Numeric x] : x ≈ (mk x).out :=
  (mk_out_equiv x).symm

instance : Zero Surreal := ⟨mk 0⟩
instance : One Surreal := ⟨mk 1⟩
instance : Inhabited Surreal := ⟨0⟩
instance : NatCast Surreal := ⟨fun n => mk n⟩
instance : IntCast Surreal := ⟨fun n => mk n⟩

instance : Add Surreal where
  add := Quotient.map₂ (fun a b ↦ ⟨a.val + b, inferInstance⟩) fun _ _ h₁ _ _ h₂ ↦ add_congr h₁ h₂

instance : Neg Surreal where
  neg := Quotient.map (fun a ↦ ⟨-a.val, inferInstance⟩) fun _ _ ↦ neg_congr

instance : Sub Surreal where
  sub := Quotient.map₂ (fun a b ↦ ⟨a.val - b, inferInstance⟩) fun _ _ h₁ _ _ h₂ ↦ sub_congr h₁ h₂

instance : NSMul Surreal where
  nsmul n := Quotient.map (fun a ↦ ⟨n • a.val, inferInstance⟩) fun _ _ ↦ nsmul_congr

instance : ZSMul Surreal where
  zsmul n := Quotient.map (fun a ↦ ⟨n • a.val, inferInstance⟩) fun _ _ ↦ zsmul_congr

instance : PartialOrder Surreal :=
  inferInstanceAs (PartialOrder (Antisymmetrization ..))

instance : LinearOrder Surreal where
  le_total := by rintro ⟨x⟩ ⟨y⟩; exact Numeric.le_total x y
  toDecidableLE := Classical.decRel _

instance : AddCommGroupWithOne Surreal where
  zero_add := by rintro ⟨x⟩; change mk (0 + x) = mk x; simp_rw [zero_add]
  add_zero := by rintro ⟨x⟩; change mk (x + 0) = mk x; simp_rw [add_zero]
  add_comm := by rintro ⟨x⟩ ⟨y⟩; change mk (x + y) = mk (y + x); simp_rw [add_comm]
  add_assoc := by rintro ⟨x⟩ ⟨y⟩ ⟨z⟩; change mk (x + y + z) = mk (x + (y + z)); simp_rw [add_assoc]
  neg_add_cancel := by rintro ⟨a⟩; exact mk_eq (neg_add_equiv _)
  nsmul_zero := by rintro ⟨a⟩; rfl
  nsmul_succ := by rintro n ⟨a⟩; rfl
  zsmul_zero' := by rintro ⟨a⟩; rfl
  zsmul_succ' := by rintro n ⟨a⟩; rfl
  zsmul_neg' := by rintro n ⟨a⟩; rfl
  sub_eq_add_neg := by rintro ⟨a⟩ ⟨b⟩; rfl

instance : IsOrderedAddMonoid Surreal where
  add_le_add_left := by rintro ⟨a⟩ ⟨b⟩ h ⟨c⟩; exact add_le_add_left (α := IGame) h _

@[simp] theorem mk_zero : mk 0 = 0 := rfl
@[simp] theorem mk_one : mk 1 = 1 := rfl
@[simp] theorem mk_add (x y : IGame) [Numeric x] [Numeric y] : mk (x + y) = mk x + mk y := rfl
@[simp] theorem mk_neg (x : IGame) [Numeric x] : mk (-x) = -mk x := rfl
@[simp] theorem mk_sub (x y : IGame) [Numeric x] [Numeric y] : mk (x - y) = mk x - mk y := rfl
@[simp] theorem mk_nsmul (n : Nat) (x : IGame) [Numeric x] : mk (n • x) = n • mk x := rfl
@[simp] theorem mk_zsmul (n : Int) (x : IGame) [Numeric x] : mk (n • x) = n • mk x := rfl

@[simp] theorem mk_le_mk {x y : IGame} [Numeric x] [Numeric y] : mk x ≤ mk y ↔ x ≤ y := .rfl
@[simp] theorem mk_lt_mk {x y : IGame} [Numeric x] [Numeric y] : mk x < mk y ↔ x < y := .rfl

theorem out_strictMono : StrictMono out := fun _ ↦ by simp [← mk_lt_mk]
@[simp] theorem out_le_out {x y : Surreal} : x.out ≤ y.out ↔ x ≤ y := out_strictMono.le_iff_le
@[simp] theorem out_lt_out {x y : Surreal} : x.out < y.out ↔ x < y := out_strictMono.lt_iff_lt
@[simp] theorem out_inj {x y : Surreal} : x.out = y.out ↔ x = y := out_strictMono.injective.eq_iff

@[simp]
theorem mk_natCast (n : ℕ) : mk n = n := rfl

@[simp]
theorem mk_intCast (n : ℤ) : mk n = n := rfl

instance : ZeroLEOneClass Surreal where
  zero_le_one := zero_le_one (α := IGame)

instance : NeZero (1 : Surreal) where
  out := by apply ne_of_gt; exact IGame.zero_lt_one

instance : Nontrivial Surreal :=
  ⟨_, _, zero_ne_one⟩

/-- Casts a `Surreal` number into a `Game`. -/
def toGame : Surreal ↪o Game where
  toFun := Quotient.lift (fun x ↦ .mk x) fun _ _ ↦ Game.mk_eq
  inj' x y := by
    cases x; cases y;
    change Game.mk _ = Game.mk _ → _
    simp [Game.mk_eq_mk, mk_eq_mk]
  map_rel_iff' := by rintro ⟨_⟩ ⟨_⟩; rfl

@[simp] theorem toGame_mk (x : IGame) [Numeric x] : toGame (mk x) = .mk x := rfl
@[simp] theorem toGame_zero : toGame 0 = 0 := rfl
@[simp] theorem toGame_one : toGame 1 = 1 := rfl

@[simp]
theorem gameMk_out (x : Surreal) : Game.mk x.out = x.toGame := by
  conv_rhs => rw [← out_eq x, toGame_mk]

theorem toGame_le_iff {a b : Surreal} : toGame a ≤ toGame b ↔ a ≤ b := by simp
theorem toGame_lt_iff {a b : Surreal} : toGame a < toGame b ↔ a < b := by simp
theorem toGame_inj {a b : Surreal} : toGame a = toGame b ↔ a = b := by simp

/-- `Surreal.toGame` as an `OrderAddMonoidHom` -/
@[simps]
def toGameAddHom : Surreal →+o Game where
  toFun := toGame
  map_zero' := rfl
  map_add' := by rintro ⟨_⟩ ⟨_⟩; rfl
  monotone' := toGame.monotone

@[simp] theorem coe_toGameAddHom : ⇑toGameAddHom = ⇑toGame := rfl

@[simp]
theorem toGame_add (x y : Surreal) : toGame (x + y) = toGame x + toGame y :=
  toGameAddHom.map_add x y

@[simp]
theorem toGame_neg (x : Surreal) : toGame (-x) = -toGame x :=
  toGameAddHom.map_neg x

@[simp]
theorem toGame_sub (x y : Surreal) : toGame (x - y) = toGame x - toGame y :=
  toGameAddHom.map_sub x y

@[simp] theorem toGame_natCast (n : ℕ) : toGame n = n := map_natCast' toGameAddHom rfl n
@[simp] theorem toGame_intCast (n : ℤ) : toGame n = n := map_intCast' toGameAddHom rfl n

/-- Construct a `Surreal` from its left and right sets, and a proof that all elements from the left
set are less than all the elements of the right set.

Note that although this function is well-defined, this function isn't injective, nor do equivalence
classes in Surreal have a canonical representative. (Note however that every short numeric game has
a unique "canonical" form!) -/
instance : OfSets Surreal.{u} (fun st ↦ ∀ x ∈ st left, ∀ y ∈ st right, x < y) where
  ofSets st H _ _ := @mk !{fun p ↦ out '' st p} (.mk (by aesop) (by simp))

theorem ofSets_eq_mk' {st : Player → Set Surreal.{u}}
    [Small.{u} (st left)] [Small.{u} (st right)]
    {H : ∀ x ∈ st left, ∀ y ∈ st right, x < y} :
    !{st} = @mk !{fun p ↦ out '' st p} (.mk (by aesop) (by simp)) :=
  rfl

theorem ofSets_eq_mk {s t : Set Surreal.{u}} [Small.{u} s] [Small.{u} t]
    {H : ∀ x ∈ s, ∀ y ∈ t, x < y} :
    !{s | t} = @mk !{out '' s | out '' t} (.mk (by aesop) (by simp)) := by
  rw [ofSets_eq_mk']
  rw! [ofSets_eq_ofSets_cases]
  rfl

theorem toGame_ofSets' (st : Player → Set Surreal.{u}) [Small.{u} (st left)] [Small.{u} (st right)]
    {H : ∀ x ∈ st left, ∀ y ∈ st right, x < y} :
    toGame !{st} = !{fun p ↦ toGame '' st p} := by
  change toGame (@mk _ (_)) = _
  simp_rw [toGame_mk, Game.mk_ofSets', Set.image_image, gameMk_out]

@[simp]
theorem toGame_ofSets (s t : Set Surreal.{u}) [Small.{u} s] [Small.{u} t]
    {H : ∀ x ∈ s, ∀ y ∈ t, x < y} :
    toGame !{s | t} = !{toGame '' s | toGame '' t} := by
  rw [toGame_ofSets']
  congr; aesop

theorem mk_ofSets' {st : Player → Set IGame.{u}}
    [Small.{u} (st left)] [Small.{u} (st right)] {H : Numeric !{st}} :
    mk !{st} =
      !{fun p ↦ .range fun x : st p ↦ mk x (h := H.of_mem_moves (p := p) (by simp))}'
      (by have := @H.left_lt_right; aesop) := by
  change _ = @mk _ (_)
  simp_rw [← toGame_inj, toGame_mk, Game.mk_ofSets']
  congr; aesop

theorem mk_ofSets {s t : Set IGame.{u}} [Small.{u} s] [Small.{u} t] {H : Numeric !{s | t}} :
    mk !{s | t} =
      !{.range fun x : s ↦ mk x (h := H.of_mem_moves (p := left) (by simp)) |
        .range fun x : t ↦ mk x (h := H.of_mem_moves (p := right) (by simp))}'
      (by have := @H.left_lt_right; aesop) := by
  rw [mk_ofSets']
  congr!; aesop

@[aesop apply unsafe]
theorem lt_ofSets_of_mem_left' {st : Player → Set Surreal.{u}}
    [Small.{u} (st .left)] [Small.{u} (st .right)]
    {H : ∀ x ∈ st .left, ∀ y ∈ st .right, x < y} {x : Surreal} (hx : x ∈ st .left) :
    x < !{st} := by
  rw [lt_iff_not_ge, ← toGame_le_iff, toGame_ofSets']
  exact Game.lf_ofSets_of_mem_left' (Set.mem_image_of_mem _ hx)

@[aesop apply unsafe]
theorem ofSets_lt_of_mem_right' {st : Player → Set Surreal.{u}}
    [Small.{u} (st .left)] [Small.{u} (st .right)]
    {H : ∀ x ∈ st .left, ∀ y ∈ st .right, x < y} {x : Surreal} (hx : x ∈ st .right) :
    !{st} < x := by
  rw [lt_iff_not_ge, ← toGame_le_iff, toGame_ofSets']
  exact Game.ofSets_lf_of_mem_right' (Set.mem_image_of_mem _ hx)

@[aesop apply unsafe]
theorem lt_ofSets_of_mem_left {s t : Set Surreal.{u}} [Small.{u} s] [Small.{u} t]
    {H : ∀ x ∈ s, ∀ y ∈ t, x < y} {x : Surreal} (hx : x ∈ s) :
    x < !{s | t} :=
  lt_ofSets_of_mem_left' hx

@[aesop apply unsafe]
theorem ofSets_lt_of_mem_right {s t : Set Surreal.{u}} [Small.{u} s] [Small.{u} t]
    {H : ∀ x ∈ s, ∀ y ∈ t, x < y} {x : Surreal} (hx : x ∈ t) :
    !{s | t} < x :=
  ofSets_lt_of_mem_right' hx

theorem ofSets_le_ofSets_iff' {st₁ st₂ : Player → Set Surreal.{u}}
    [Small.{u} (st₁ .left)] [Small.{u} (st₁ .right)]
    [Small.{u} (st₂ .left)] [Small.{u} (st₂ .right)]
    {H₁ : ∀ x ∈ st₁ .left, ∀ y ∈ st₁ .right, x < y}
    {H₁ : ∀ x ∈ st₂ .left, ∀ y ∈ st₂ .right, x < y} :
    !{st₁} ≤ !{st₂} ↔ (∀ z ∈ st₁ .left, z < !{st₂}) ∧ (∀ z ∈ st₂ .right, !{st₁} < z) := by
  simp_rw [lt_iff_not_ge, ← toGame_le_iff, toGame_ofSets',
    Game.ofSets_le_ofSets_iff', Set.forall_mem_image]

theorem ofSets_lt_ofSets_iff' {st₁ st₂ : Player → Set Surreal.{u}}
    [Small.{u} (st₁ .left)] [Small.{u} (st₁ .right)]
    [Small.{u} (st₂ .left)] [Small.{u} (st₂ .right)]
    {H₁ : ∀ x ∈ st₁ .left, ∀ y ∈ st₁ .right, x < y}
    {H₁ : ∀ x ∈ st₂ .left, ∀ y ∈ st₂ .right, x < y} :
    !{st₁} < !{st₂} ↔ (∃ z ∈ st₂ .left, !{st₁} ≤ z) ∨ (∃ z ∈ st₁ .right, z ≤ !{st₂}) := by
  rw [← not_le, ofSets_le_ofSets_iff']
  push +distrib Not
  rfl

theorem ofSets_le_ofSets_iff {s₁ t₁ s₂ t₂ : Set Surreal.{u}}
    [Small.{u} s₁] [Small.{u} t₁] [Small.{u} s₂] [Small.{u} t₂]
    {H₁ : ∀ x ∈ s₁, ∀ y ∈ t₁, x < y} {H₁ : ∀ x ∈ s₂, ∀ y ∈ t₂, x < y} :
    !{s₁ | t₁} ≤ !{s₂ | t₂} ↔ (∀ z ∈ s₁, z < !{s₂ | t₂}) ∧ (∀ z ∈ t₂, !{s₁ | t₁} < z) :=
  ofSets_le_ofSets_iff'

theorem ofSets_lt_ofSets_iff {s₁ t₁ s₂ t₂ : Set Surreal.{u}}
    [Small.{u} s₁] [Small.{u} t₁] [Small.{u} s₂] [Small.{u} t₂]
    {H₁ : ∀ x ∈ s₁, ∀ y ∈ t₁, x < y} {H₁ : ∀ x ∈ s₂, ∀ y ∈ t₂, x < y} :
    !{s₁ | t₁} < !{s₂ | t₂} ↔ (∃ z ∈ s₂, !{s₁ | t₁} ≤ z) ∨ (∃ z ∈ t₁, z ≤ !{s₂ | t₂}) :=
  ofSets_lt_ofSets_iff'

theorem zero_def : (0 : Surreal) = !{fun _ ↦ ∅} := by apply (mk_ofSets' ..).trans; congr!; simp
theorem one_def : (1 : Surreal) = !{{0} | ∅} := by apply (mk_ofSets ..).trans; congr! <;> aesop

instance : DenselyOrdered Surreal where
  dense a b hab := ⟨!{{a} | {b}},
    lt_ofSets_of_mem_left (Set.mem_singleton a), ofSets_lt_of_mem_right (Set.mem_singleton b)⟩

protected theorem _root_.IGame.Numeric.exists_between
    {x y : IGame} [Numeric x] [Numeric y] (h : x < y) : ∃ z, Numeric z ∧ x < z ∧ z < y := by
  obtain ⟨z, hxz, hzy⟩ := exists_between (Surreal.mk_lt_mk.2 h)
  refine ⟨z.out, inferInstance, ?_, ?_⟩ <;> simpa [← Surreal.mk_lt_mk]

end Surreal

section NumberAvoid

/-! ### Number avoidance -/

namespace IGame

/-- The weak **number avoidance theorem**: if `x` is numeric and `y` is not equivalent to a number,
then the winning move in `x ⧏ y` is in `y`. -/
theorem Numeric.exists_le_left_of_lf_of_notMem {x y : IGame} [x.Numeric]
    (h : x ⧏ y) (hy : .mk y ∉ Set.range Surreal.toGame) : ∃ z ∈ yᴸ, x ≤ z := by
  induction x using IGame.moveRecOn generalizing ‹x.Numeric› with | ind x ih
  rw [lf_iff_exists_le] at h
  rcases h with h | ⟨z, hzx, hzy⟩
  · exact h
  numeric
  obtain ⟨w, hwy, hzw⟩ := ih .right z hzx fun hyz => hy ⟨.mk z, Game.mk_eq_mk.2 ⟨hzy, hyz⟩⟩
  exact ⟨w, hwy, (Numeric.lt_right hzx).le.trans hzw⟩

/-- The weak **number avoidance theorem**: if `y` is numeric and `x` is not equivalent to a number,
then the winning move in `x ⧏ y` is in `x`. -/
theorem Numeric.exists_right_le_of_lf_of_notMem {x y : IGame} [y.Numeric]
    (h : x ⧏ y) (hx : .mk x ∉ Set.range Surreal.toGame) : ∃ z ∈ xᴿ, z ≤ y := by
  rw [← IGame.neg_le_neg_iff] at h
  suffices hnx : Game.mk (-x) ∉ Set.range Surreal.toGame by
    simpa using Numeric.exists_le_left_of_lf_of_notMem h hnx
  intro ⟨z, hz⟩
  apply hx
  rw [← neg_neg x, Game.mk_neg, ← hz, ← Surreal.toGame_neg]
  exact Set.mem_range_self (-z)

end IGame
end NumberAvoid

end

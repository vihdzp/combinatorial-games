/-
Copyright (c) 2025 Aaron Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Liu
-/
module

public import CombinatorialGames.Game.Canonical
public import CombinatorialGames.Surreal.Ordinal

import Mathlib.Algebra.Order.Group.OrderIso

/-!
# Birthdays of surreals

We define the birthday of a surreal number as the smallest birthday of all numeric pre-games
equivalent to it.

The numeric condition can be removed to yield an equivalent definition, but that is proved in
`CombinatorialGames.Surreal.Birthday.Cut`.
-/

universe u

public noncomputable section

namespace Surreal
open IGame NatOrdinal Order Set

/--
The birthday of a surreal number is defined as the least birthday
among all *numeric* pre-games that define it.

The numeric condition can be removed, see `Surreal.birthday_toGame`.
-/
def birthday (x : Surreal.{u}) : NatOrdinal.{u} :=
  sInf (IGame.birthday '' {c | ∃ _ : Numeric c, mk c = x})

theorem birthday_eq_iGameBirthday (x : Surreal)
    : ∃ (y : IGame) (_ : Numeric y), mk y = x ∧ y.birthday = birthday x := by
  simp_rw [exists_and_right]
  refine csInf_mem (s := (IGame.birthday '' {c | _})) (image_nonempty.2 ?_)
  exact ⟨_, _, x.out_eq⟩

theorem birthday_mk_le (x : IGame) [Numeric x] : birthday (mk x) ≤ x.birthday :=
  csInf_le' ⟨x, ⟨_, rfl⟩, rfl⟩

/-- See `Surreal.birthday_toGame` for the equality. -/
theorem birthday_toGame_le (x : Surreal) : x.toGame.birthday ≤ x.birthday := by
  obtain ⟨c, _, rfl, h⟩ := birthday_eq_iGameBirthday x
  rw [← h, toGame_mk]
  exact Game.birthday_mk_le c

@[simp]
theorem birthday_zero : birthday 0 = 0 := by simpa using birthday_mk_le 0

@[simp]
theorem birthday_eq_zero {x : Surreal} : birthday x = 0 ↔ x = 0 := by
  obtain ⟨_, _, _, _⟩ := birthday_eq_iGameBirthday x
  refine ⟨fun _ ↦ ?_, ?_⟩ <;> simp_all

private theorem birthday_neg_le (x : Surreal) : (-x).birthday ≤ x.birthday := by
  obtain ⟨y, _, rfl, hy⟩ := birthday_eq_iGameBirthday x
  rw [← hy, ← IGame.birthday_neg]
  exact birthday_mk_le _

@[simp]
theorem birthday_neg (x : Surreal) : (-x).birthday = x.birthday := by
  apply (birthday_neg_le x).antisymm
  simpa using birthday_neg_le (-x)

theorem le_toSurreal_birthday (x : Surreal) : x ≤ x.birthday.toSurreal := by
  obtain ⟨y, _, rfl, hy⟩ := birthday_eq_iGameBirthday x
  rw [← hy]
  exact y.le_toIGame_birthday

theorem neg_toSurreal_birthday_le (x : Surreal) : -x.birthday.toSurreal ≤ x := by
  simpa [neg_le] using le_toSurreal_birthday (-x)

@[simp]
theorem birthday_toSurreal (o : NatOrdinal) : birthday o.toSurreal = o := by
  apply le_antisymm
  · simpa using birthday_mk_le o.toIGame
  · simpa using o.toSurreal.le_toSurreal_birthday

@[simp, norm_cast]
theorem birthday_natCast (n : ℕ) : birthday n = n := by simpa using birthday_toSurreal n

@[simp, norm_cast]
theorem birthday_intCast (n : ℤ) : birthday n = n.natAbs := by
  induction n using Int.negInduction with
  | nat n => rw [Int.cast_natCast, Int.natAbs_natCast, birthday_natCast]
  | neg ih n => rw [Int.cast_neg, birthday_neg, Int.natAbs_neg, ih]

@[simp]
theorem birthday_ofNat (n : ℕ) [n.AtLeastTwo] : birthday ofNat(n) = n := birthday_natCast n

@[simp]
theorem birthday_one : birthday 1 = 1 := by simpa using birthday_natCast 1

theorem _root_.IGame.Fits.gameBirthday_le {x y : IGame} [Numeric x] (h : Fits x y)
    : Game.birthday (.mk y) ≤ birthday (.mk x) := by
  obtain ⟨x', _, hx', hxb⟩ := Surreal.birthday_eq_iGameBirthday (.mk x)
  obtain ⟨z, hzx, hzy⟩ := (h.congr (mk_eq_mk.1 hx'.symm)).exists_wsubposition_equiv
  rw [← Game.mk_eq hzy, ← hxb]
  exact (Game.birthday_mk_le z).trans <| birthday_le_of_wsubposition hzx

theorem _root_.IGame.Fits.gameBirthday_lt {x y : IGame} [Numeric x] (h : Fits x y) (he : ¬ x ≈ y)
    : Game.birthday (.mk y) < birthday (.mk x) := by
  apply h.gameBirthday_le.lt_of_not_ge
  contrapose he
  obtain ⟨z, _, hz, hz'⟩ := birthday_eq_iGameBirthday (.mk x)
  rw [← hz'] at he
  rw [eq_comm, mk_eq_mk] at hz
  exact hz.trans <| (h.congr hz).equiv_of_forall_birthday_le fun w _ hw ↦
    he.trans (hw.gameBirthday_le.trans <| birthday_mk_le _)

theorem _root_.IGame.Fits.surrealBirthday_le {x y : IGame} [Numeric x] [Numeric y] (h : Fits x y)
    : birthday (.mk y) ≤ birthday (.mk x) := by
  obtain ⟨x', _, hx', hxb⟩ := Surreal.birthday_eq_iGameBirthday (.mk x)
  obtain ⟨z, hzx, hzy⟩ := (h.congr (mk_eq_mk.1 hx'.symm)).exists_wsubposition_equiv
  numeric
  rw [← hxb, ← mk_eq hzy]
  exact (birthday_mk_le z).trans <| birthday_le_of_wsubposition hzx

theorem _root_.IGame.Fits.surrealBirthday_lt
    {x y : IGame} [Numeric x] [Numeric y] (h : Fits x y) (he : ¬ x ≈ y)
    : birthday (.mk y) < birthday (.mk x) := by
  apply h.surrealBirthday_le.lt_of_not_ge
  contrapose he
  obtain ⟨z, _, hz, hz'⟩ := birthday_eq_iGameBirthday (.mk x)
  rw [← hz'] at he
  rw [eq_comm, mk_eq_mk] at hz
  exact hz.trans <| (h.congr hz).equiv_of_forall_birthday_le fun w _ hw ↦
    he.trans (hw.surrealBirthday_le.trans <| birthday_mk_le _)

theorem _root_.IGame.exists_le_left_of_gameBirthday_le
    {x y : IGame} [Numeric x] (h : x < y) (hxy : birthday (mk x) ≤ Game.birthday (.mk y))
    : ∃ z ∈ yᴸ, x ≤ z := by
  contrapose! hxy
  exact Fits.gameBirthday_lt ⟨hxy, fun z hz hzx ↦ lf_right hz (hzx.trans h.le)⟩ h.not_antisymmRel

theorem _root_.IGame.exists_right_le_of_gameBirthday_le
    {x y : IGame} [Numeric x] (h : y < x) (hxy : birthday (mk x) ≤ Game.birthday (.mk y))
    : ∃ z ∈ yᴿ, z ≤ x := by
  contrapose! hxy
  exact Fits.gameBirthday_lt ⟨fun z hz hxz ↦ left_lf hz (h.le.trans hxz), hxy⟩
    h.not_antisymmRel_symm

theorem _root_.IGame.exists_le_left_of_surrealBirthday_le
    {x y : IGame} [Numeric x] [Numeric y] (h : x < y) (hxy : birthday (mk x) ≤ birthday (mk y))
    : ∃ z ∈ yᴸ, x ≤ z := by
  contrapose! hxy
  exact Fits.surrealBirthday_lt ⟨hxy, fun z hz hzx ↦ lf_right hz (hzx.trans h.le)⟩ h.not_antisymmRel

theorem _root_.IGame.exists_right_le_of_surrealBirthday_le
    {x y : IGame} [Numeric x] [Numeric y] (h : y < x) (hxy : birthday (mk x) ≤ birthday (mk y))
    : ∃ z ∈ yᴿ, z ≤ x := by
  contrapose! hxy
  exact Fits.surrealBirthday_lt ⟨fun z hz hxz ↦ left_lf hz (h.le.trans hxz), hxy⟩
    h.not_antisymmRel_symm

theorem birthday_ofSets_le_of_btwn'
    {st : Player → Set Surreal.{u}} {z : Surreal} [Small.{u} (st .left)] [Small.{u} (st .right)]
    {H : ∀ x ∈ st .left, ∀ y ∈ st .right, x < y}
    (hL : ∀ x ∈ st .left, x < z) (hR : ∀ y ∈ st .right, z < y)
    : !{st}.birthday ≤ z.birthday := by
  generalize_proofs
  rw [ofSets_eq_mk', ← out_eq z]
  generalize_proofs
  apply IGame.Fits.surrealBirthday_le
  simp_all [IGame.Fits]

theorem birthday_ofSets_lt_of_btwn'
    {st : Player → Set Surreal.{u}} {z : Surreal} [Small.{u} (st .left)] [Small.{u} (st .right)]
    (hL : ∀ x ∈ st .left, x < z) (hR : ∀ y ∈ st .right, z < y) (h : !{st} ≠ z)
    : !{st}.birthday < z.birthday := by
  generalize_proofs
  rw [ofSets_eq_mk', ← out_eq z]
  generalize_proofs
  apply IGame.Fits.surrealBirthday_lt
  · simp_all [IGame.Fits]
  · rwa [← mk_eq_mk, ← ofSets_eq_mk', out_eq, eq_comm]

theorem birthday_ofSets_le_of_btwn
    {s t : Set Surreal.{u}} {z : Surreal} [Small.{u} s] [Small.{u} t]
    (hL : ∀ x ∈ s, x < z) (hR : ∀ y ∈ t, z < y)
    : !{s | t}.birthday ≤ z.birthday :=
  birthday_ofSets_le_of_btwn' hL hR

theorem birthday_ofSets_lt_of_btwn
    {s t : Set Surreal.{u}} {z : Surreal} [Small.{u} s] [Small.{u} t]
    (hL : ∀ x ∈ s, x < z) (hR : ∀ y ∈ t, z < y) (h : !{s | t} ≠ z)
    : !{s | t}.birthday < z.birthday :=
  birthday_ofSets_lt_of_btwn' hL hR h

theorem ofSets_eq_of_forall_birthday_le'
    {st : Player → Set Surreal.{u}} {z : Surreal} [Small.{u} (st .left)] [Small.{u} (st .right)]
    (hL : ∀ x ∈ st .left, x < z) (hR : ∀ y ∈ st .right, z < y)
    (h : ∀ w, (∀ x ∈ st .left, x < w) → (∀ y ∈ st .right, w < y) → z.birthday ≤ w.birthday)
    : !{st} = z := by
  by_contra hz
  exact (birthday_ofSets_lt_of_btwn' hL hR hz).not_ge <|
    h _ (fun x ↦ lt_ofSets_of_mem_left') (fun x ↦ ofSets_lt_of_mem_right')

theorem ofSets_eq_of_forall_birthday_le
    {s t : Set Surreal.{u}} {z : Surreal} [Small.{u} s] [Small.{u} t]
    (hL : ∀ x ∈ s, x < z) (hR : ∀ y ∈ t, z < y)
    (h : ∀ w, (∀ x ∈ s, x < w) → (∀ y ∈ t, w < y) → z.birthday ≤ w.birthday)
    : !{s | t} = z :=
  ofSets_eq_of_forall_birthday_le' hL hR h

theorem birthday_ofSets_le'
    {st : Player → Set Surreal.{u}} [∀ p, Small.{u} (st p)]
    {H : ∀ x ∈ st left, ∀ y ∈ st right, x < y}
    : !{st}.birthday ≤ sSup ((fun x => birthday x + 1) '' iUnion st) := by
  choose f hfn hfx hfb using birthday_eq_iGameBirthday
  have : Numeric !{fun p => f '' st p} := by
    rw [numeric_def]
    simp_rw [moves_ofSets, forall_mem_image]
    refine ⟨fun x hx y hy => ?_, fun p x _ => hfn x⟩
    rw [← mk_lt_mk, hfx x, hfx y]
    exact H x hx y hy
  calc
    _ = _ :=
      congrArg birthday <| by
        rw [← toGame_inj, toGame_ofSets', toGame_mk, Game.mk_ofSets']
        simp_rw [image_image, ← toGame_mk, hfx]
    _ ≤ _ := birthday_mk_le !{fun p => f '' st p}
    _ = _ := by simp_rw [IGame.birthday_ofSets', image_iUnion, image_image, hfb]

theorem birthday_ofSets_le
    {s t : Set Surreal.{u}} [Small.{u} s] [Small.{u} t] {H : ∀ x ∈ s, ∀ y ∈ t, x < y}
    : !{s | t}.birthday
      ≤ max (sSup ((fun x => birthday x + 1) '' s)) (sSup ((fun x => birthday x + 1) '' t)) := by
  grw [birthday_ofSets_le']
  rw [← sUnion_range, Player.range_cases, sUnion_pair, Set.image_union,
    csSup_union' (bddAbove_of_small _) (bddAbove_of_small _)]

theorem birthday_ofSets_singleton_lt_of_birthday_eq
    {o : NatOrdinal} {x y : Surreal} (hx : birthday x = o) (hy : birthday y = o) (hxy : x < y)
    : birthday !{{x} | {y}} < o := by
  obtain ⟨x, nx, rfl, hxb⟩ := birthday_eq_iGameBirthday x
  obtain ⟨y, ny, rfl, hyb⟩ := birthday_eq_iGameBirthday y
  have nxy : !{{x} | {y}}.Numeric := by rw [numeric_def]; aesop
  have mxy : mk !{{x} | {y}} = !{{mk x} | {mk y}} := by simp [mk_ofSets]
  by_contra hbxy
  apply hxy.ne
  rw [mk_eq_mk]
  apply Fits.antisymm
  · constructor
    · intro z hzy hxz
      numeric
      have hzx : ¬ z ≤ x := by
        intro hzx
        apply hx.not_lt
        grw [mk_eq_mk.2 ⟨hxz, hzx⟩, birthday_mk_le, birthday_lt_of_mem_moves hzy, hyb, hy]
      have hzf : z.Fits !{{x} | {y}} := by
        constructor
        · rwa [moves_left_ofSets, Set.forall_mem_singleton]
        · rw [moves_right_ofSets, Set.forall_mem_singleton]
          exact left_lf hzy
      obtain ⟨w, hwz, hwxy⟩ := hzf.exists_wsubposition_equiv
      apply hbxy
      have := Numeric.wsubposition hwz
      grw [← mxy, ← mk_eq_mk.2 hwxy, birthday_mk_le, birthday_le_of_wsubposition hwz,
        birthday_lt_of_mem_moves hzy, hyb, hy]
    · intro z hz
      exact ((mk_lt_mk.1 hxy).trans (Numeric.lt_right hz)).not_ge
  · constructor
    · intro z hz
      exact ((Numeric.left_lt hz).trans (mk_lt_mk.1 hxy)).not_ge
    · intro z hzx hzy
      numeric
      have hyz : ¬ y ≤ z := by
        intro hyz
        apply hy.not_lt
        grw [mk_eq_mk.2 ⟨hyz, hzy⟩, birthday_mk_le, birthday_lt_of_mem_moves hzx, hxb, hx]
      have hzf : z.Fits !{{x} | {y}} := by
        constructor
        · rw [moves_left_ofSets, Set.forall_mem_singleton]
          exact lf_right hzx
        · rwa [moves_right_ofSets, Set.forall_mem_singleton]
      obtain ⟨w, hwz, hwxy⟩ := hzf.exists_wsubposition_equiv
      apply hbxy
      have := Numeric.wsubposition hwz
      grw [← mxy, ← mk_eq_mk.2 hwxy, birthday_mk_le, birthday_le_of_wsubposition hwz,
        birthday_lt_of_mem_moves hzx, hxb, hx]

theorem birthday_add_le (x y : Surreal) : (x + y).birthday ≤ x.birthday + y.birthday := by
  obtain ⟨a, _, ha, ha'⟩ := birthday_eq_iGameBirthday x
  obtain ⟨b, _, hb, hb'⟩ := birthday_eq_iGameBirthday y
  rw [← ha', ← hb', ← ha, ← hb, ← IGame.birthday_add]
  exact birthday_mk_le _

theorem birthday_sub_le (x y : Surreal) : (x - y).birthday ≤ x.birthday + y.birthday := by
  simpa [sub_eq_add_neg] using birthday_add_le x (-y)

theorem birthday_eq_one {x : Surreal} : birthday x = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hx
    obtain ⟨x, nx, rfl, hxb⟩ := birthday_eq_iGameBirthday x
    rw [← hxb, IGame.birthday_eq_one] at hx
    obtain rfl | rfl | rfl := hx
    · simp
    · simp
    · absurd nx
      exact not_numeric_star
  · rintro (rfl | rfl) <;> simp

theorem birthday_le_one {x : Surreal} : birthday x ≤ 1 ↔ x = 0 ∨ x = 1 ∨ x = -1 := by
  rw [le_one_iff, birthday_eq_one, birthday_eq_zero]

/-- This was, until recently, an open problem.

See https://github.com/gaearon/gonshor-birthday for a proof. -/
theorem_wanted birthday_mul_le (x y : Surreal) : (x * y).birthday ≤ x.birthday * y.birthday

/-- Surreals with a bounded birthday form a small set. -/
instance small_setOfPred_birthday_le (o : NatOrdinal.{u}) : Small.{u} {x | birthday x ≤ o} := by
  have h₁ : {x | birthday x ≤ o} ⊆ toGame ⁻¹' {x | x.birthday ≤ o} := by
    intro x hx
    exact x.birthday_toGame_le.trans hx
  have h₂ := Set.restrictPreimage_injective {x | x.birthday ≤ o} toGame.injective
  have : Small.{u} (toGame ⁻¹' {x | x.birthday ≤ o}) := small_of_injective h₂
  exact small_subset h₁

/-- Surreals with a bounded birthday form a small set. -/
instance small_setOfPred_birthday_lt (o : NatOrdinal.{u}) : Small.{u} {x | birthday x < o} := by
  refine small_subset (?_ : {x : Surreal | x.birthday < o} ⊆ {x : Surreal | x.birthday ≤ o})
  simp +contextual [le_of_lt]

end Surreal

/-! ## Canonical forms -/

namespace IGame
open Surreal

theorem exists_le_left_of_le_gameBirthday
    {x y : IGame} [Numeric x] (h : x < y) (hxy : Surreal.birthday (mk x) ≤ Game.birthday (.mk y))
    : ∃ z ∈ yᴸ, x ≤ z := by
  contrapose! hxy
  exact Fits.gameBirthday_lt ⟨hxy, fun z hz hzx ↦ lf_right hz (hzx.trans h.le)⟩ h.not_antisymmRel

theorem exists_right_le_of_le_gameBirthday
    {x y : IGame} [Numeric x] (h : y < x) (hxy : Surreal.birthday (mk x) ≤ Game.birthday (.mk y))
    : ∃ z ∈ yᴿ, z ≤ x := by
  contrapose! hxy
  exact Fits.gameBirthday_lt ⟨fun z hz hxz ↦ left_lf hz (h.le.trans hxz), hxy⟩
    h.not_antisymmRel_symm

theorem exists_le_left_of_le_surrealBirthday
    {x y : IGame} [Numeric x] [Numeric y]
    (h : x < y) (hxy : Surreal.birthday (mk x) ≤ Surreal.birthday (mk y))
    : ∃ z ∈ yᴸ, x ≤ z := by
  contrapose! hxy
  exact Fits.surrealBirthday_lt ⟨hxy, fun z hz hzx ↦ lf_right hz (hzx.trans h.le)⟩ h.not_antisymmRel

theorem exists_right_le_of_le_surrealBirthday
    {x y : IGame} [Numeric x] [Numeric y]
    (h : y < x) (hxy : Surreal.birthday (mk x) ≤ Surreal.birthday (mk y))
    : ∃ z ∈ yᴿ, z ≤ x := by
  contrapose! hxy
  exact Fits.surrealBirthday_lt ⟨fun z hz hxz ↦ left_lf hz (h.le.trans hxz), hxy⟩
    h.not_antisymmRel_symm

theorem IsUnreversed.birthday_le
    {x y : IGame} [Numeric x] [Numeric y] (h : x ≈ y) (hx : IsUnreversed x)
    : x.birthday ≤ y.birthday := by
  by_contra! hyx
  rw [lt_birthday_iff] at hyx
  obtain ⟨p, z, hz, hyz⟩ := hyx
  have hz' := hx.of_mem_moves hz
  cases p with
  | left =>
    have hzx := Numeric.left_lt hz
    grw [h] at hzx
    numeric
    have ⟨w, hw, hwy⟩ := exists_right_le_of_le_surrealBirthday hzx ?_
    · apply hx.lf_of_mem_moves_left_of_mem_moves_right hz hw
      grw [hwy, h]
    · grw [birthday_mk_le, hyz]
      obtain ⟨w, hw, hwz, hwz'⟩ := birthday_eq_iGameBirthday (mk z)
      rw [← hwz']
      exact IGame.IsUnreversed.birthday_le (mk_eq_mk.1 hwz).symm hz'
  | right =>
    have hzx := Numeric.lt_right hz
    grw [h] at hzx
    numeric
    have ⟨w, hw, hwy⟩ := exists_le_left_of_le_surrealBirthday hzx ?_
    · apply hx.lf_of_mem_moves_right_of_mem_moves_left hz hw
      grw [← hwy, h]
    · grw [birthday_mk_le, hyz]
      obtain ⟨w, hw, hwz, hwz'⟩ := birthday_eq_iGameBirthday (mk z)
      rw [← hwz']
      exact IGame.IsUnreversed.birthday_le (mk_eq_mk.1 hwz).symm hz'
termination_by x
decreasing_by igame_wf

theorem IsUnreversed.surrealBirthday_eq {x : IGame} [Numeric x] (hx : IsUnreversed x)
    : Surreal.birthday (.mk x) = x.birthday := by
  obtain ⟨y, _, hy, hy'⟩ := Surreal.birthday_eq_iGameBirthday (.mk x)
  apply (birthday_mk_le x).antisymm
  rw [← hy']
  exact IsUnreversed.birthday_le (mk_eq_mk.1 hy.symm) hx

end IGame

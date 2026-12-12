/-
Copyright (c) 2025 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios, Aaron Liu
-/
module

public import CombinatorialGames.Surreal.Cut.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop

import CombinatorialGames.Mathlib.WithTop

/-!
# Birthday of cuts

We introduce the birthday of a (surreal) cut as `Cut.birthday`, and relate it to the birthdays of
games and surreal numbers.

This definition doesn't exist in the literature, but it's useful in proving results about the
birthdays of games. In particular, it allows us to prove the equality
`birthday_toGame : x.toGame.birthday = x.birthday` for surreal numbers `x`. See
https://mathoverflow.net/a/497645/147705 for a "plaintext" version of this proof.
-/

universe u

open Set

open Pointwise in
@[to_additive (attr := simp)]
theorem forall_mem_smulSet {α β : Type*} [SMul α β] {a : α} {s : Set β} {p : β → Prop} :
    (∀ x ∈ a • s, p x) ↔ ∀ x ∈ s, p (a • x) :=
  forall_mem_image

open Pointwise in
@[to_additive (attr := simp)]
theorem exists_mem_smulSet {α β : Type*} [SMul α β] {a : α} {s : Set β} {p : β → Prop} :
    (∃ x ∈ a • s, p x) ↔ ∃ x ∈ s, p (a • x) :=
  exists_mem_image

theorem sInf_eq_bot_iff_bot_mem {α : Type*}
    [CompleteLinearOrder α] [Nontrivial α] [WellFoundedLT α] {s : Set α} : sInf s = ⊥ ↔ ⊥ ∈ s := by
  refine ⟨fun hs ↦ ?_, csInf_eq_bot_of_bot_mem⟩
  rw [← hs]
  obtain rfl | hs := s.eq_empty_or_nonempty
  · simp at hs
  · exact csInf_mem hs

@[simp]
theorem Order.add_one_ne_zero {α : Type*} [Add α] [Zero α] [One α] [PartialOrder α]
    [SuccAddOrder α] [IsBotZeroClass α] [Nontrivial α] (x : α) : x + 1 ≠ 0 := by
  let := IsBotZeroClass.toOrderBot α
  rw [← succ_eq_add_one, ← bot_eq_zero]
  exact succ_ne_bot x

theorem Order.le_add_one {α : Type*} [Preorder α] [Add α] [One α] [SuccAddOrder α]
    (x : α) : x ≤ x + 1 :=
  succ_eq_add_one x ▸ le_succ x

public noncomputable section

namespace Surreal.Cut

/-! ### Birthday of cuts -/

/-- The birthday of a cut `x` is defined as the infimum of `⨆ a ∈ s, a.birthday + 1` over all
sets `s` of surreals where either the infimum of the left cuts or the supremum of right cuts of `s`
equals `x`.

The birthday takes values in `WithTop NatOrdinal`. Cuts with birthday `⊤` are precisely those where
the set `s` is not small.

This isn't a term in the literature, but it's useful for proving that birthdays of surreals equal
those of their associated games. -/
def birthday (x : Cut) : WithTop NatOrdinal :=
  sInf <| (fun s ↦ sSup ((fun x ↦ x.birthday + 1) '' s)) ''
     {s | sInf (leftSurreal '' s) = x ∨ sSup (rightSurreal '' s) = x}

theorem birthday_eq_sSup_birthday (x : Cut) :
    ∃ s : Set Surreal, (sInf (leftSurreal '' s) = x ∨ sSup (rightSurreal '' s) = x) ∧
      sSup ((fun x ↦ (x.birthday : WithTop _) + 1) '' s) = birthday x := by
  have H := csInf_mem (α := WithTop NatOrdinal)
    (s := (fun s ↦ sSup ((fun x ↦ x.birthday + 1) '' s)) ''
      {s | sInf (leftSurreal '' s) = x ∨ sSup (rightSurreal '' s) = x})
        (image_nonempty.2 ⟨_, Or.inr <| sSup_rightSurreal_left x⟩)
  exact H

theorem birthday_sInf_leftSurreal_le (s : Set Surreal) :
    (sInf (leftSurreal '' s)).birthday ≤
      sSup ((fun x ↦ (x.birthday : WithTop _) + 1) '' s)  :=
  csInf_le' ⟨s, by simp⟩

theorem birthday_sSup_rightSurreal_le (s : Set Surreal) :
    (sSup (rightSurreal '' s)).birthday ≤
      (sSup ((fun x ↦ (x.birthday : WithTop _) + 1) '' s)) :=
  csInf_le' ⟨s, by simp⟩

theorem birthday_iInf_leftSurreal_le {ι : Type*} (f : ι → Surreal) :
    (⨅ i, leftSurreal (f i)).birthday ≤ ⨆ i, ((f i).birthday : WithTop _) + 1 := by
  convert birthday_sInf_leftSurreal_le (range f) <;>
  simp [iInf, iSup, ← range_comp']

theorem birthday_iSup_rightSurreal_le {ι : Type*} (f : ι → Surreal) :
    (⨆ i, rightSurreal (f i)).birthday ≤ ⨆ i, ((f i).birthday : WithTop _) + 1 := by
  convert birthday_sSup_rightSurreal_le (range f) <;>
  simp [iSup, ← range_comp']

theorem birthday_sInf_leftSurreal_le' (s : Set Surreal.{u}) [Small.{u} s] :
    (sInf (leftSurreal '' s)).birthday ≤
      (sSup ((fun x ↦ x.birthday + 1) '' s) : NatOrdinal) := by
  apply (birthday_sInf_leftSurreal_le s).trans_eq
  rw [WithTop.coe_sSup' (NatOrdinal.bddAbove_of_small _)]
  simp [image_image]

theorem birthday_sSup_rightSurreal_le' (s : Set Surreal.{u}) [Small.{u} s] :
    (sSup (rightSurreal '' s)).birthday ≤
      (sSup ((fun x ↦ x.birthday + 1) '' s) : NatOrdinal) := by
  apply (birthday_sSup_rightSurreal_le s).trans_eq
  rw [WithTop.coe_sSup' (NatOrdinal.bddAbove_of_small _)]
  simp [image_image]

theorem birthday_iInf_leftSurreal_le' {ι : Type*} (f : ι → Surreal.{u}) [Small.{u} ι] :
    (⨅ i, leftSurreal (f i)).birthday ≤ ⨆ i, (f i).birthday + 1 := by
  convert birthday_sInf_leftSurreal_le' (range f) <;>
  simp [iInf, iSup, ← range_comp']

theorem birthday_iSup_rightSurreal_le' {ι : Type*} (f : ι → Surreal.{u}) [Small.{u} ι] :
    (⨆ i, rightSurreal (f i)).birthday ≤ ⨆ i, (f i).birthday + 1 := by
  convert birthday_sSup_rightSurreal_le' (range f) <;>
  simp [iSup, ← range_comp']

theorem birthday_lt_sSup_birthday {a : Surreal} {s : Set Surreal} (ha : a ∈ s) :
    a.birthday < sSup ((fun x : Surreal ↦ (x.birthday : WithTop NatOrdinal) + 1) '' s) := by
  rw [lt_sSup_iff]
  refine ⟨a.birthday + 1, ?_, ?_⟩
  · use a
  · exact WithTop.coe_lt_coe.2 <| lt_add_one a.birthday

theorem sSup_birthday_lt_top_iff {s : Set Surreal.{u}} :
    sSup ((fun x : Surreal ↦ (x.birthday : WithTop NatOrdinal) + 1) '' s) < ⊤ ↔ Small.{u} s := by
  refine ⟨fun hs ↦ ?_, fun _ ↦ NatOrdinal.withTop_sSup_lt_top.2 <| by simp⟩
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hs.ne
  refine small_subset (s := {x : Surreal | x.birthday < a}) fun x hx ↦ ?_
  rw [mem_ofPred, ← WithTop.coe_lt_coe, ha]
  exact birthday_lt_sSup_birthday hx

theorem sSup_birthday_eq_top_iff {s : Set Surreal.{u}} :
    sSup ((fun x : Surreal ↦ (x.birthday : WithTop NatOrdinal) + 1) '' s) = ⊤ ↔ ¬ Small.{u} s := by
  simpa using sSup_birthday_lt_top_iff.not

@[simp]
theorem birthday_bot : birthday ⊥ = 0 := by
  simpa using birthday_sSup_rightSurreal_le ∅

@[simp]
theorem birthday_top : birthday ⊤ = 0 := by
  simpa using birthday_sInf_leftSurreal_le ∅

@[simp]
theorem birthday_eq_zero {x : Cut} : birthday x = 0 ↔ x = ⊥ ∨ x = ⊤ := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> simp⟩
  rw [birthday, ← bot_eq_zero, sInf_eq_bot_iff_bot_mem] at h
  obtain ⟨s, rfl | rfl, hs⟩ := h <;>
  · dsimp at hs
    rw [← bot_eq_zero, sSup_eq_bot] at hs
    simp_all

private theorem birthday_neg_le (x : Cut) : (-x).birthday ≤ x.birthday := by
  obtain ⟨x, rfl | rfl, hx⟩ := birthday_eq_sSup_birthday x
  · rw [← hx, neg_sInf, neg_leftSurreal_image]
    convert ← birthday_sSup_rightSurreal_le _ using 2
    apply image_neg_of_apply_neg_eq
    simp
  · rw [← hx, neg_sSup, neg_rightSurreal_image]
    convert ← birthday_sInf_leftSurreal_le _ using 2
    apply image_neg_of_apply_neg_eq
    simp

@[simp]
theorem birthday_neg (x : Cut) : (-x).birthday = x.birthday := by
  apply (birthday_neg_le x).antisymm
  simpa using birthday_neg_le (-x)

@[simp]
theorem birthday_leftSurreal (x : Surreal) : (leftSurreal x).birthday = x.birthday + 1 := by
  apply le_antisymm
  · simpa using birthday_sInf_leftSurreal_le {x}
  · by_contra! hx
    obtain ⟨y, hy | hy, hy'⟩ := birthday_eq_sSup_birthday (leftSurreal x)
    · have := leftSurreal_mem_of_sInf_eq hy
      simp_rw [mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right] at this
      apply (Order.add_one_le_of_lt <| birthday_lt_sSup_birthday this).not_gt
      rwa [hy']
    · rw [← hy', ← WithTop.coe_add_one] at hx
      have := sSup_birthday_lt_top_iff.1 (hx.trans (WithTop.coe_lt_top _))
      simpa using leftSurreal_mem_of_sSup_eq hy

@[simp]
theorem birthday_rightSurreal (x : Surreal) : (rightSurreal x).birthday = x.birthday + 1 := by
  simpa [← neg_rightSurreal] using birthday_leftSurreal (-x)

theorem birthday_of_numeric (x : Cut) [hx : x.Numeric] : x.birthday = x.toSurreal.birthday + 1 := by
  cases hx <;> simp

theorem exists_birthday_lt_of_mem_Ioo {x y z : Cut} (h : y ∈ Ioo x z) :
    ∃ a : Surreal, a.birthday < y.birthday ∧ Fits a x z := by
  obtain ⟨y, rfl | rfl, hy⟩ := birthday_eq_sSup_birthday y
  · have hz := h.2
    simp_rw [sInf_lt_iff, mem_image, exists_exists_and_eq_and, leftSurreal_lt_iff] at hz
    obtain ⟨a, ⟨hay, haz⟩⟩ := hz
    refine ⟨a, hy ▸ birthday_lt_sSup_birthday hay, ⟨?_, haz⟩⟩
    rw [← le_leftSurreal_iff]
    apply h.1.le.trans
    aesop
  · have hz := h.1
    simp_rw [lt_sSup_iff, mem_image, exists_exists_and_eq_and, lt_rightSurreal_iff] at hz
    obtain ⟨a, ⟨hay, hax⟩⟩ := hz
    refine ⟨a, hy ▸ birthday_lt_sSup_birthday hay, ⟨hax, ?_⟩⟩
    rw [← rightSurreal_le_iff]
    apply h.2.le.trans'
    aesop

theorem birthday_iInf_le {ι : Type*} (f : ι → Cut) : (⨅ i, f i).birthday ≤ ⨆ i, (f i).birthday := by
  obtain ⟨x, hx⟩ | hx := exists_or_forall_not (IsLeast (range f))
  · obtain ⟨i, rfl⟩ := hx.1
    convert le_iSup _ i
    exact congrArg _ hx.csInf_eq
  · have : ∀ i, ∃ j, f j < f i := by simpa [IsLeast, lowerBounds] using hx
    choose g hg using this
    have (i : ι) : f (g i) ∈ Ioo (iInf f) (f i) := ⟨(hg _).trans_le' (iInf_le ..), hg i⟩
    choose t ht using fun i ↦ exists_birthday_lt_of_mem_Ioo (this i)
    trans (⨅ i, leftSurreal (t i)).birthday
    · apply (congrArg ..).le
      apply le_antisymm <;> rw [le_iInf_iff] <;> intro i
      · exact (ht i).2.le_leftSurreal
      · exact iInf_le_of_le i <| (leftSurreal_lt_rightSurreal _).le.trans (ht i).2.rightSurreal_le
    · apply (birthday_iInf_leftSurreal_le _).trans
      rw [iSup_le_iff]
      exact fun i ↦ (Order.add_one_le_of_lt (ht i).1).trans (le_iSup (birthday ∘ f) _)

theorem birthday_iSup_le {ι : Type*} (f : ι → Cut) : (⨆ i, f i).birthday ≤ ⨆ i, (f i).birthday := by
  rw [← birthday_neg, neg_iSup]
  simpa using birthday_iInf_le (fun i ↦ -f i)

theorem birthday_sInf_le (s : Set Cut) : (sInf s).birthday ≤ sSup (birthday '' s) := by
  rw [sInf_eq_iInf', sSup_image']
  exact birthday_iInf_le _

theorem birthday_sSup_le (s : Set Cut) : (sSup s).birthday ≤ sSup (birthday '' s) := by
  rw [sSup_eq_iSup', sSup_image']
  exact birthday_iSup_le _

theorem birthday_simplestBtwn_le {x y : Cut.{u}} (h : x < y) :
    (simplestBtwn h).birthday ≤ max x.birthday y.birthday := by
  obtain ⟨s, rfl | rfl, hx⟩ := birthday_eq_sSup_birthday x
  · simp_rw [sInf_lt_iff, mem_image, exists_exists_and_eq_and, leftSurreal_lt_iff] at h
    obtain ⟨a, ha, hay⟩ := h
    apply (WithTop.coe_le_coe.2 <| birthday_simplestBtwn_le_of_fits _).trans
    · exact le_max_of_le_left (hx ▸ (birthday_lt_sSup_birthday ha).le)
    · refine ⟨?_, hay⟩
      aesop
  obtain ⟨t, rfl | rfl, hy⟩ := birthday_eq_sSup_birthday y; swap
  · simp_rw [lt_sSup_iff, mem_image, exists_exists_and_eq_and, lt_rightSurreal_iff] at h
    obtain ⟨a, ha, hay⟩ := h
    apply (WithTop.coe_le_coe.2 <| birthday_simplestBtwn_le_of_fits _).trans
    · exact le_max_of_le_right (hy ▸ (birthday_lt_sSup_birthday ha).le)
    · refine ⟨hay, ?_⟩
      aesop
  rw [← hx, ← hy]
  by_cases hs : Small.{u} s; swap
  · rw [← sSup_birthday_eq_top_iff] at hs
    simp [hs]
  by_cases ht : Small.{u} t; swap
  · rw [← sSup_birthday_eq_top_iff] at ht
    simp [ht]
  have H : ∀ x ∈ s, ∀ y ∈ t, x < y := by
    intro x hx y hy
    have H₁ := le_sSup (mem_image_of_mem rightSurreal hx)
    have H₂ := sInf_le (mem_image_of_mem leftSurreal hy)
    simpa using (H₁.trans_lt h).trans_le H₂
  trans (!{s | t}.birthday : WithTop NatOrdinal)
  · rw [WithTop.coe_le_coe]
    apply birthday_simplestBtwn_le_of_fits
    unfold Fits
    aesop
  · apply (WithTop.coe_le_coe.2 <| birthday_ofSets_le ..).trans_eq
    simp [WithTop.coe_sSup' (NatOrdinal.bddAbove_of_small _), image_image]

private theorem birthday_game_le (x : IGame) :
    (supLeft x).birthday ≤ x.birthday ∧ (infRight x).birthday ≤ x.birthday ∧
    (leftGame (.mk x)).birthday ≤ x.birthday + 1 ∧
    (rightGame (.mk x)).birthday ≤ x.birthday + 1 := by
  have H₁ : (supLeft x).birthday ≤ x.birthday := by
    rw [supLeft, iSup_subtype']
    apply (birthday_iSup_le _).trans <| iSup_le fun i ↦ (birthday_game_le _).2.2.2.trans ?_
    rw [← WithTop.coe_add_one, WithTop.coe_le_coe, Order.add_one_le_iff]
    exact IGame.birthday_lt_of_mem_moves i.prop
  have H₂ : (infRight x).birthday ≤ x.birthday := by
    rw [infRight, iInf_subtype']
    apply (birthday_iInf_le _).trans <| iSup_le fun i ↦ (birthday_game_le _).2.2.1.trans ?_
    rw [← WithTop.coe_add_one, WithTop.coe_le_coe, Order.add_one_le_iff]
    exact IGame.birthday_lt_of_mem_moves i.prop
  use H₁, H₂
  obtain h | h := lt_or_ge (supLeft x) (infRight x)
  · rw [← simplestBtwn_supLeft_infRight h, leftGame_toGame, rightGame_toGame]
    constructor <;>
      simpa using add_le_add_left ((birthday_simplestBtwn_le h).trans (max_le H₁ H₂)) _
  · rw [leftGame_eq_supLeft_of_le h, rightGame_eq_infRight_of_le h]
    refine ⟨H₁.trans ?_, H₂.trans ?_⟩ <;>
      exact (WithTop.coe_lt_coe.2 <| Order.lt_add_one_iff.2 le_rfl).le
termination_by x
decreasing_by igame_wf

theorem birthday_supLeft_le (x : IGame) : (supLeft x).birthday ≤ x.birthday :=
  (birthday_game_le x).1

theorem birthday_infRight_le (x : IGame) : (infRight x).birthday ≤ x.birthday :=
  (birthday_game_le x).2.1

theorem birthday_leftGame_le (x : Game) : (leftGame x).birthday ≤ x.birthday + 1 := by
  obtain ⟨x, rfl, hx⟩ := x.birthday_eq_iGameBirthday
  apply (birthday_game_le x).2.2.1.trans
  rw [hx]

theorem birthday_rightGame_le (x : Game) : (rightGame x).birthday ≤ x.birthday + 1 := by
  obtain ⟨x, rfl, hx⟩ := x.birthday_eq_iGameBirthday
  apply (birthday_game_le x).2.2.2.trans
  rw [hx]

theorem birthday_leftGame_le_of_notMem {x : Game} (hx : x ∉ Set.range Surreal.toGame) :
    (leftGame x).birthday ≤ x.birthday := by
  obtain ⟨x, rfl, hxb⟩ := x.birthday_eq_iGameBirthday
  rw [← infRight_le_supLeft_iff] at hx
  grw [leftGame_eq_supLeft_of_le hx, birthday_supLeft_le, hxb]

theorem birthday_rightGame_le_of_notMem {x : Game} (hx : x ∉ Set.range Surreal.toGame) :
    (rightGame x).birthday ≤ x.birthday := by
  obtain ⟨x, rfl, hxb⟩ := x.birthday_eq_iGameBirthday
  rw [← infRight_le_supLeft_iff] at hx
  grw [rightGame_eq_infRight_of_le hx, birthday_infRight_le, hxb]

/-- The smallest birthday among *numeric* games equivalent to a surreal, is also the smallest
birthday among *all* games in general. -/
@[simp]
theorem _root_.Surreal.birthday_toGame (x : Surreal) : x.toGame.birthday = x.birthday := by
  apply (birthday_toGame_le x).antisymm
  obtain ⟨y, hy, hy'⟩ := (toGame x).birthday_eq_iGameBirthday
  have he : y ≈ x.out := by rw [← Game.mk_eq_mk]; simpa
  have hsi := supLeft_lt_infRight_of_equiv_numeric he
  have hs := simplestBtwn_supLeft_infRight hsi
  rw [hy, toGame_inj] at hs
  rw [← WithTop.coe_le_coe]
  exact (hs ▸ birthday_simplestBtwn_le hsi).trans <|
    hy' ▸ max_le (birthday_supLeft_le y) (birthday_infRight_le y)

theorem numeric_iff_birthday {x : Cut} : x.Numeric ↔ ¬Order.IsSuccPrelimit x.birthday := by
  constructor <;> intro h
  · rw [birthday_of_numeric, ← WithTop.coe_add_one, WithTop.isSuccPrelimit_coe_iff]
    exact Order.not_isSuccPrelimit_add_one _
  · rw [Order.not_isSuccPrelimit_iff] at h
    obtain ⟨b, hb⟩ := h
    cases b with | top => simp at hb | coe b
    obtain ⟨s, hx | hx, hsb⟩ := birthday_eq_sSup_birthday x
    · by_cases! hs : ∃ u ∈ s, ∀ v ∈ s, u ≤ v
      · obtain ⟨u, hus, hu⟩ := hs
        obtain rfl : x = leftSurreal u := by
          apply le_antisymm <;> aesop
        constructor
      · have hbs := Order.succ_eq_of_covBy hb
        rw [Order.succ_eq_add_one, ← WithTop.coe_add_one, ← hsb] at hbs
        have he (v : s) : ∃ c, c ≤ v.val ∧ c.birthday < b ∧ ∃ w ∈ s, w ≤ c := by
          obtain ⟨w, hws, hwv⟩ := hs v v.prop
          have hvb := birthday_lt_sSup_birthday v.prop
          have hwb := birthday_lt_sSup_birthday hws
          rw [← hbs, WithTop.coe_lt_coe, Order.lt_add_one_iff] at hvb hwb
          obtain hvb | hvb := hvb.eq_or_lt
          · obtain hwb | hwb := hwb.eq_or_lt
            · exact ⟨_, (ofSets_lt_of_mem_right (mem_singleton v.val)).le,
                birthday_ofSets_singleton_lt_of_birthday_eq hwb hvb hwv,
                w, hws, (lt_ofSets_of_mem_left (mem_singleton w)).le⟩
            · exact ⟨w, hwv.le, hwb, w, hws, le_rfl⟩
          · exact ⟨v, le_rfl, hvb, v, v.prop, le_rfl⟩
        choose vv hvv hvb hvw using he
        have hxv : x = sInf (leftSurreal '' Set.range vv) := by
          rw [← hx, sInf_image, sInf_image, iInf_range, ← iInf_subtype'']
          apply le_antisymm <;> (
              refine le_iInf fun i => ?_
              rw [le_leftSurreal_iff, right_iInf, mem_iUnion])
          · simp_rw [Subtype.exists, exists_prop]
            exact hvw i
          · exact ⟨i, hvv i⟩
        absurd hb.lt.not_ge
        grw [hxv, birthday_sInf_le]
        simp_rw [sSup_le_iff, Set.forall_mem_image, Set.forall_mem_range]
        intro v
        rw [birthday_leftSurreal, ← WithTop.coe_add_one, WithTop.coe_le_coe, Order.add_one_le_iff]
        apply hvb
    · by_cases! hs : ∃ u ∈ s, ∀ v ∈ s, v ≤ u
      · obtain ⟨u, hus, hu⟩ := hs
        obtain rfl : x = rightSurreal u := by
          apply le_antisymm <;> aesop
        constructor
      · have hbs := Order.succ_eq_of_covBy hb
        rw [Order.succ_eq_add_one, ← WithTop.coe_add_one, ← hsb] at hbs
        have he (v : s) : ∃ c, v.val ≤ c ∧ c.birthday < b ∧ ∃ w ∈ s, c ≤ w := by
          obtain ⟨w, hws, hvw⟩ := hs v v.prop
          have hvb := birthday_lt_sSup_birthday v.prop
          have hwb := birthday_lt_sSup_birthday hws
          rw [← hbs, WithTop.coe_lt_coe, Order.lt_add_one_iff] at hvb hwb
          obtain hvb | hvb := hvb.eq_or_lt
          · obtain hwb | hwb := hwb.eq_or_lt
            · exact ⟨_, (lt_ofSets_of_mem_left (mem_singleton v.val)).le,
                birthday_ofSets_singleton_lt_of_birthday_eq hvb hwb hvw,
                w, hws, (ofSets_lt_of_mem_right (mem_singleton w)).le⟩
            · exact ⟨w, hvw.le, hwb, w, hws, le_rfl⟩
          · exact ⟨v, le_rfl, hvb, v, v.prop, le_rfl⟩
        choose vv hvv hvb hvw using he
        have hxv : x = sSup (rightSurreal '' Set.range vv) := by
          rw [← hx, sSup_image, sSup_image, iSup_range, ← iSup_subtype'']
          apply le_antisymm <;> (
              refine iSup_le fun i => ?_
              rw [rightSurreal_le_iff, left_iSup, mem_iUnion])
          · exact ⟨i, hvv i⟩
          · simp_rw [Subtype.exists, exists_prop]
            exact hvw i
        absurd hb.lt.not_ge
        grw [hxv, birthday_sSup_le]
        simp_rw [sSup_le_iff, Set.forall_mem_image, Set.forall_mem_range]
        intro v
        rw [birthday_rightSurreal, ← WithTop.coe_add_one, WithTop.coe_le_coe, Order.add_one_le_iff]
        apply hvb

theorem birthday_vadd_le (x : Surreal) (y : Cut) : (x +ᵥ y).birthday ≤ x.birthday + y.birthday := by
  obtain ⟨s, rfl | rfl, hs⟩ := y.birthday_eq_sSup_birthday
  · grw [vadd_sInf, birthday_sInf_le]
    apply sSup_le
    simp_rw [forall_mem_image, forall_mem_vaddSet, forall_mem_image, vadd_leftSurreal,
      birthday_leftSurreal, ← hs]
    intro y hy
    grw [birthday_add_le, WithTop.coe_add, add_assoc]
    apply add_le_add_right <| le_sSup (mem_image_of_mem _ hy)
  · grw [vadd_sSup, birthday_sSup_le]
    apply sSup_le
    simp_rw [forall_mem_image, forall_mem_vaddSet, forall_mem_image, vadd_rightSurreal,
      birthday_rightSurreal, ← hs]
    intro y hy
    grw [birthday_add_le, WithTop.coe_add, add_assoc]
    apply add_le_add_right <| le_sSup (mem_image_of_mem _ hy)

/-! ### Small cuts -/

/-- We say that a cut is small when it's either
the infimum of left cuts or the supremum of right cuts from a `Small` set of surreals. -/
protected class inductive Small : (x : Cut.{u}) → Prop where
  | protected infLeft (s : Set Surreal) [Small.{u} s] : Cut.Small (sInf (leftSurreal '' s))
  | protected supRight (s : Set Surreal) [Small.{u} s] : Cut.Small (sSup (rightSurreal '' s))

attribute [instance] Small.infLeft Small.supRight

theorem small_iff_birthday {x : Cut} : x.Small ↔ birthday x < ⊤ := by
  constructor
  · rintro (⟨s, _⟩ | ⟨s, _⟩)
    · grw [birthday_sInf_leftSurreal_le', WithTop.coe_lt_top]
    · grw [birthday_sSup_rightSurreal_le', WithTop.coe_lt_top]
  · obtain ⟨s, rfl | rfl, hb⟩ := birthday_eq_sSup_birthday x
    · rw [← hb, sSup_birthday_lt_top_iff]
      exact @Small.infLeft s
    · rw [← hb, sSup_birthday_lt_top_iff]
      exact @Small.supRight s

theorem Small.birthday_lt_top (x : Cut) [x.Small] : birthday x < ⊤ :=
  small_iff_birthday.1 ‹_›

theorem birthday_eq_small_sSup_birthday (x : Cut.{u}) [x.Small] :
    ∃ s : Set Surreal, Small.{u} s ∧ (sInf (leftSurreal '' s) = x ∨ sSup (rightSurreal '' s) = x) ∧
      sSup ((fun x ↦ (x.birthday : WithTop _) + 1) '' s) = birthday x := by
  obtain ⟨s, hs, hsb⟩ := x.birthday_eq_sSup_birthday
  refine ⟨s, ?_, hs, hsb⟩
  rw [← sSup_birthday_lt_top_iff, hsb]
  exact Small.birthday_lt_top x

protected instance Numeric.small (x : Cut) [x.Numeric] : x.Small := by
  cases ‹x.Numeric› with
  | leftSurreal x => simpa using Small.infLeft {x}
  | rightSurreal x => simpa using Small.supRight {x}

@[simp]
theorem small_neg_iff {x : Cut} : (-x).Small ↔ x.Small := by simp [small_iff_birthday]

protected instance Small.neg (x : Cut) [x.Small] : (-x).Small := small_neg_iff.2 ‹_›

protected instance Small.bot : Cut.Small ⊥ := by simpa using Small.supRight ∅
protected instance Small.top : Cut.Small ⊤ := by simpa using Small.infLeft ∅

protected instance Small.leftGame (x : Game) : (leftGame x).Small := by
  grw [small_iff_birthday, birthday_leftGame_le]
  simp

protected instance Small.rightGame (x : Game) : (rightGame x).Small := by
  grw [small_iff_birthday, birthday_rightGame_le]
  simp

protected instance Small.supLeft (x : IGame) : (supLeft x).Small := by
  grw [small_iff_birthday, birthday_supLeft_le]
  simp

protected instance Small.infRight (x : IGame) : (infRight x).Small := by
  grw [small_iff_birthday, birthday_infRight_le]
  simp

protected instance Small.iSup {ι : Type*} [Small.{u} ι] (f : ι → Cut.{u}) [∀ i, (f i).Small] :
    (⨆ i, f i).Small := by
  grw [small_iff_birthday, birthday_iSup_le]
  rw [← sSup_range, NatOrdinal.withTop_sSup_lt_top, Set.forall_mem_range]
  exact fun i => Small.birthday_lt_top (f i)

protected instance Small.iInf {ι : Type*} [Small.{u} ι] (f : ι → Cut.{u}) [∀ i, (f i).Small] :
    (⨅ i, f i).Small := by
  grw [small_iff_birthday, birthday_iInf_le]
  rw [← sSup_range, NatOrdinal.withTop_sSup_lt_top, Set.forall_mem_range]
  exact fun i => Small.birthday_lt_top (f i)

protected theorem Small.sSup {s : Set Cut.{u}} [Small.{u} s] (hs : ∀ x ∈ s, x.Small) :
    (sSup s).Small := by
  grw [small_iff_birthday, birthday_sSup_le]
  rw [NatOrdinal.withTop_sSup_lt_top, Set.forall_mem_image]
  exact fun x hx => (hs x hx).birthday_lt_top

protected theorem Small.sInf {s : Set Cut.{u}} [Small.{u} s] (hs : ∀ x ∈ s, x.Small) :
    (sInf s).Small := by
  grw [small_iff_birthday, birthday_sInf_le]
  rw [NatOrdinal.withTop_sSup_lt_top, Set.forall_mem_image]
  exact fun x hx => (hs x hx).birthday_lt_top

protected instance Small.vadd (x : Surreal) (y : Cut) [y.Small] : (x +ᵥ y).Small := by
  grw [small_iff_birthday, birthday_vadd_le]
  simp [Small.birthday_lt_top]

/-- The `player` of a `Small` cut `x` is either `left` if `x` is
the greatest lower bound of a `Small` set of surreals, or it's `right` if `x` is
the least upper bound of a `Small` set of surreals.
The sign expansion of a cut ends with a constant sequence of `1`s iff its player is `left`,
and it ends with a constant sequence of `-1`s iff its player is `right`. -/
@[nolint unusedArguments]
def player (x : Cut.{u}) [x.Small] : Player :=
  open scoped Classical in
  if ∃ s : Set Surreal, Small.{u} s ∧ sInf (leftSurreal '' s) = x then .left else .right

@[simp]
theorem player_infLeft (s : Set Surreal.{u}) [Small.{u} s] :
    @player (sInf (leftSurreal '' s)) (.infLeft s) = .left := by
  apply ite_eq_left
  exact ⟨s, ‹_›, rfl⟩

@[simp]
theorem player_supRight (s : Set Surreal.{u}) [Small.{u} s] :
    @player (sSup (rightSurreal '' s)) (.supRight s) = .right := by
  apply ite_eq_right
  intro ⟨t, _, hst⟩
  by_cases! hlt : ∀ x ∈ s, ∀ y ∈ t, x < y
  · apply hst.not_gt
    rw [lt_iff_nonempty_inter]
    exact ⟨!{s | t},
      by simp +contextual [Surreal.lt_ofSets_of_mem_left],
      by simp +contextual [Surreal.ofSets_lt_of_mem_right]⟩
  · obtain ⟨x, hx, y, hy, hyx⟩ := hlt
    apply hst.not_lt
    rw [lt_iff_nonempty_inter]
    refine ⟨y, ?_, isLowerSet_left _ hyx ?_⟩
    · rw [right_sInf, biUnion_image]
      exact mem_biUnion hy (mem_right_leftSurreal.2 le_rfl)
    · rw [left_sSup, biUnion_image]
      exact mem_biUnion hx (mem_right_leftSurreal.2 le_rfl)

theorem exists_of_player_eq_left {x : Cut.{u}} [x.Small] (hx : x.player = .left) :
    ∃ s : Set Surreal, Small.{u} s ∧ sInf (leftSurreal '' s) = x ∧
      sSup ((fun x ↦ (x.birthday : WithTop _) + 1) '' s) = birthday x := by
  obtain ⟨s, hs, rfl | rfl, hsb⟩ := x.birthday_eq_small_sSup_birthday
  · exact ⟨s, hs, rfl, hsb⟩
  · simp at hx

theorem exists_of_player_eq_right {x : Cut.{u}} [x.Small] (hx : x.player = .right) :
    ∃ s : Set Surreal, Small.{u} s ∧ sSup (rightSurreal '' s) = x ∧
      sSup ((fun x ↦ (x.birthday : WithTop _) + 1) '' s) = birthday x := by
  obtain ⟨s, hs, rfl | rfl, hsb⟩ := x.birthday_eq_small_sSup_birthday
  · simp at hx
  · exact ⟨s, hs, rfl, hsb⟩

@[simp]
theorem player_iInf_leftSurreal {ι : Type*} [Small.{u} ι] (f : ι → Surreal.{u}) :
    player (⨅ i, .leftSurreal (f i)) = .left := by
  simp_rw [← sInf_range, Set.range_comp' leftSurreal f]
  apply player_infLeft

@[simp]
theorem player_iSup_rightSurreal {ι : Type*} [Small.{u} ι] (f : ι → Surreal.{u}) :
    player (⨆ i, .rightSurreal (f i)) = .right := by
  simp_rw [← sSup_range, Set.range_comp' rightSurreal f]
  apply player_supRight

@[simp] theorem player_top : player ⊤ = .left := by simpa using player_infLeft ∅
@[simp] theorem player_bot : player ⊥ = .right := by simpa using player_supRight ∅

@[simp]
theorem player_leftSurreal (x : Surreal) : (leftSurreal x).player = .left := by
  simpa using player_infLeft {x}

@[simp]
theorem player_rightSurreal (x : Surreal) : (rightSurreal x).player = .right := by
  simpa using player_supRight {x}

@[simp]
theorem player_neg (x : Cut) [x.Small] : player (-x) = -player x := by
  cases ‹x.Small› <;> simp

@[simp]
theorem player_vadd (x : Surreal) (y : Cut) [y.Small] : player (x +ᵥ y) = player y := by
  cases ‹y.Small› with
  | infLeft s =>
    simp_rw [vadd_sInf, ← image_vadd, image_image, vadd_leftSurreal]
    rw! [← Set.image_image leftSurreal]
    rw [player_infLeft, player_infLeft]
  | supRight s =>
    simp_rw [vadd_sSup, ← image_vadd, image_image, vadd_rightSurreal]
    rw! [← Set.image_image rightSurreal]
    rw [player_supRight, player_supRight]

theorem exists_max_or_player_iSup_eq_right {ι : Type*} [Small.{u} ι] (f : ι → Cut.{u})
    [(⨆ i, f i).Small] : (∃ i, ∀ j, f j ≤ f i) ∨ (⨆ i, f i).player = .right := by
  rw [or_iff_not_imp_left]
  push Not
  intro h
  choose s hs using h
  suffices hc : ⨆ i, f i = ⨆ i, .rightSurreal (simplestBtwn (hs i)) by
    simp_rw [hc, player_iSup_rightSurreal]
  apply le_antisymm
  · refine iSup_le fun i => le_iSup_of_le i ?_
    grw [← leftSurreal_le_rightSurreal, le_leftSurreal_iff]
    exact (fits_simplestBtwn (hs i)).left
  · refine iSup_le fun i => le_iSup_of_le (s i) ?_
    rw [rightSurreal_le_iff]
    exact (fits_simplestBtwn (hs i)).right

theorem exists_min_or_player_iInf_eq_left {ι : Type*} [Small.{u} ι] (f : ι → Cut.{u})
    [(⨅ i, f i).Small] : (∃ i, ∀ j, f i ≤ f j) ∨ (⨅ i, f i).player = .left := by
  have : (⨆ i, -f i).Small := by rwa [← neg_iInf, small_neg_iff]
  simpa [← neg_iInf, ← Player.eq_neg] using exists_max_or_player_iSup_eq_right (fun i => -(f i))

theorem exists_max_or_player_sSup_eq_right (s : Set Cut.{u}) [Small.{u} s]
    [(sSup s).Small] : (∃ i ∈ s, ∀ j ∈ s, j ≤ i) ∨ (sSup s).player = .right := by
  revert ‹(sSup s).Small›
  simp_rw [sSup_eq_iSup', Subtype.forall', ← exists_prop, Subtype.exists']
  apply exists_max_or_player_iSup_eq_right

theorem exists_min_or_player_sInf_eq_left (s : Set Cut.{u}) [Small.{u} s]
    [(sInf s).Small] : (∃ i ∈ s, ∀ j ∈ s, i ≤ j) ∨ (sInf s).player = .left := by
  revert ‹(sInf s).Small›
  simp_rw [sInf_eq_iInf', Subtype.forall', ← exists_prop, Subtype.exists']
  apply exists_min_or_player_iInf_eq_left

theorem birthday_leftGame_lt_of_notMem_of_player_eq {x : Game}
    (hxs : x ∉ Set.range Surreal.toGame) (hx : (leftGame x).player = .left) :
    (leftGame x).birthday < x.birthday := by
  obtain ⟨x, rfl, hxb⟩ := x.birthday_eq_iGameBirthday
  rw [← infRight_le_supLeft_iff] at hxs
  simp_rw [leftGame_eq_supLeft_of_le hxs, supLeft, ← iSup_subtype''] at hx ⊢
  obtain ⟨c, hc⟩ := (exists_max_or_player_iSup_eq_right _).resolve_right
    (ne_of_eq_of_ne hx Player.left_ne_right)
  have hs : ⨆ i : x.moves .left, rightGame (.mk i) = rightGame (.mk c) :=
    iSup_eq_of_forall_le_of_forall_lt_exists_gt hc fun w hw => ⟨c, hw⟩
  grw [← hxb, ← IGame.birthday_lt_of_mem_moves c.prop, hs, ← Game.birthday_mk_le]
  apply birthday_rightGame_le_of_notMem
  intro ⟨y, hy⟩
  simp_rw [hs, ← hy, rightGame_toGame, player_rightSurreal] at hx
  exact Player.right_ne_left hx

theorem birthday_rightGame_lt_of_notMem_of_player_eq {x : Game}
    (hxs : x ∉ Set.range Surreal.toGame) (hx : (rightGame x).player = .right) :
    (rightGame x).birthday < x.birthday := by
  rw [← birthday_neg, ← Game.birthday_neg, ← leftGame_neg]
  apply birthday_leftGame_lt_of_notMem_of_player_eq
  · intro ⟨c, hc⟩
    apply hxs
    rw [← neg_neg x, ← hc, ← toGame_neg]
    exact mem_range_self (-c)
  · simpa [← Player.eq_neg] using hx

theorem birthday_simplestBtwn_lt_left {x y : Cut} [x.Small]
    (hx : x.player = .left) (h : x < y) :
    (simplestBtwn h).birthday < x.birthday := by
  obtain ⟨s, hs, hsb⟩ := x.birthday_eq_sSup_birthday
  have hbs : Small s := by
    rw [← sSup_birthday_lt_top_iff, hsb]
    exact Small.birthday_lt_top x
  obtain rfl | rfl := hs.symm
  · simp at hx
  obtain ⟨c, hcs, hcy⟩ := exists_mem_image.1 (sInf_lt_iff.1 h)
  grw [← hsb, ← le_sSup (mem_image_of_mem _ hcs), ← WithTop.coe_add_one, WithTop.coe_lt_coe,
    Order.lt_add_one_iff]
  apply birthday_simplestBtwn_le_of_fits
  exact ⟨right_subset_right_iff.2 (sInf_le (mem_image_of_mem _ hcs)) (by simp), by simpa using hcy⟩

theorem birthday_simplestBtwn_lt_right {x y : Cut} [y.Small]
    (hy : y.player = .right) (h : x < y) :
    (simplestBtwn h).birthday < y.birthday := by
  obtain ⟨t, ht, htb⟩ := y.birthday_eq_sSup_birthday
  have hbt : Small t := by
    rw [← sSup_birthday_lt_top_iff, htb]
    exact Small.birthday_lt_top y
  obtain rfl | rfl := ht
  · simp at hy
  obtain ⟨c, hct, hcx⟩ := exists_mem_image.1 (lt_sSup_iff.1 h)
  grw [← htb, ← le_sSup (mem_image_of_mem _ hct), ← WithTop.coe_add_one, WithTop.coe_lt_coe,
    Order.lt_add_one_iff]
  apply birthday_simplestBtwn_le_of_fits
  exact ⟨by simpa using hcx, left_subset_left_iff.2 (le_sSup (mem_image_of_mem _ hct)) (by simp)⟩

theorem birthday_simplestBtwn_lt_min {x y : Cut} [x.Small] [y.Small]
    (hx : x.player = .left) (hy : y.player = .right) (h : x < y) :
    (simplestBtwn h).birthday < min x.birthday y.birthday :=
  lt_min
    (birthday_simplestBtwn_lt_left hx h)
    (birthday_simplestBtwn_lt_right hy h)

/-- If `y ≤ x` are small cuts, with `x` a right cut and `y` a left cut, then
they're the respective right and left stops of some game whose birthday is bounded by
the birthdays of `x` and `y`. -/
theorem exists_leftGame_rightGame_eq_birthday_eq_of_le_of_player_eq_right_left {x y : Cut}
    [x.Small] [y.Small] (hxp : x.player = .right) (hyp : y.player = .left) (h : y ≤ x) :
    ∃ g : Game, leftGame g = x ∧ rightGame g = y ∧ g.birthday = max x.birthday y.birthday := by
  choose f nf hf hfb using birthday_eq_iGameBirthday
  obtain ⟨s, hbs, rfl, hs⟩ := exists_of_player_eq_right hxp
  obtain ⟨t, hbt, rfl, ht⟩ := exists_of_player_eq_left hyp
  let sr := !{f '' s | f '' t}
  have hsl : supLeft sr = sSup (rightSurreal '' s) := by
    unfold sr supLeft
    rw [IGame.moves_left_ofSets, iSup_image, sSup_image]
    simp_rw [((toGame_mk _).symm.trans (congrArg toGame (hf _))), rightGame_toGame]
  have hsr : infRight sr = sInf (leftSurreal '' t) := by
    unfold sr infRight
    rw [IGame.moves_right_ofSets, iInf_image, sInf_image]
    simp_rw [((toGame_mk _).symm.trans (congrArg toGame (hf _))), leftGame_toGame]
  have hgl : leftGame (Game.mk sr) = sSup (rightSurreal '' s) := by
    rw [← hsl]
    apply leftGame_eq_supLeft_of_le
    rwa [hsl, hsr]
  have hgr : rightGame (Game.mk sr) = sInf (leftSurreal '' t) := by
    rw [← hsr]
    apply rightGame_eq_infRight_of_le
    rwa [hsl, hsr]
  have hgs : Game.mk sr ∉ Set.range Surreal.toGame := by
    rwa [← rightGame_le_leftGame_iff, hgr, hgl]
  refine ⟨Game.mk sr, hgl, hgr, le_antisymm ?_ ?_⟩
  · grw [Game.birthday_mk_le, IGame.birthday_ofSets, ← hs, ← ht]
    simp_rw [WithTop.coe_max, WithTop.coe_sSup' (NatOrdinal.bddAbove_of_small _),
      Set.image_image, hfb, WithTop.coe_add_one]
    rfl
  · grw [← hgl, ← hgr, birthday_leftGame_le_of_notMem hgs,
      birthday_rightGame_le_of_notMem hgs, max_self]

/-- If `y ≤ x` are small cuts, with `x` and `y` both right cuts other than `⊥`, then
they're the respective right and left stops of some game whose birthday is bounded by
the birthdays of `x` and `y`. -/
theorem exists_leftGame_rightGame_eq_birthday_eq_of_le_of_player_eq_right_right {x y : Cut}
    [x.Small] [y.Small] (hxp : x.player = .right) (hyp : y.player = .right)
    (hyb : y ≠ ⊥) (h : y ≤ x) :
    ∃ g : Game, leftGame g = x ∧ rightGame g = y ∧
      g.birthday = max x.birthday (y.birthday + 1) := by
  choose f nf hf hfb using birthday_eq_iGameBirthday
  obtain ⟨s, hbs, rfl, hs⟩ := exists_of_player_eq_right hxp
  obtain ⟨sr, rfl, -, hyb⟩ :=
    exists_leftGame_rightGame_eq_birthday_eq_of_le_of_player_eq_right_left
      hyp (player_leftSurreal (simplestBtwn hyb.bot_lt))
      ((leftSurreal_le_rightSurreal _).trans (rightSurreal_le_iff.2 (fits_simplestBtwn _).2))
  rw [birthday_leftSurreal, max_eq_left (Order.add_one_le_of_lt
    (birthday_simplestBtwn_lt_right hyp _))] at hyb
  obtain ⟨sr, rfl, hsrb⟩ := sr.birthday_eq_iGameBirthday
  let up := !{f '' s | {sr}}
  have hul : supLeft up = sSup (rightSurreal '' s) := by
    unfold up supLeft
    rw [IGame.moves_left_ofSets, iSup_image, sSup_image]
    simp_rw [((toGame_mk _).symm.trans (congrArg toGame (hf _))), rightGame_toGame]
  have hur : infRight up = leftGame (.mk sr) := by
    unfold up infRight
    simp
  have hgl : leftGame (Game.mk up) = sSup (rightSurreal '' s) := by
    rw [← hul]
    apply leftGame_eq_supLeft_of_le
    rwa [hul, hur]
  have hgr : rightGame (Game.mk up) = leftGame (.mk sr) := by
    rw [← hur]
    apply rightGame_eq_infRight_of_le
    rwa [hul, hur]
  have hgs : Game.mk up ∉ Set.range Surreal.toGame := by
    rwa [← rightGame_le_leftGame_iff, hgr, hgl]
  refine ⟨Game.mk up, hgl, hgr, le_antisymm ?_ ?_⟩
  · grw [Game.birthday_mk_le, IGame.birthday_ofSets, ← hs, ← hyb, ← hsrb]
    simp_rw [WithTop.coe_max, WithTop.coe_sSup' (NatOrdinal.bddAbove_of_small _),
      Set.image_image, hfb, WithTop.coe_add_one, Set.image_singleton, sSup_singleton]
    rfl
  · grw [← hgl, ← hgr, birthday_leftGame_le_of_notMem hgs]
    apply max_le le_rfl
    apply Order.add_one_le_of_lt
    apply birthday_rightGame_lt_of_notMem_of_player_eq hgs
    simp_rw [hgr, hyp]

/-- If `y ≤ x` are small cuts, with `x` and `y` both left cuts other than `⊤`, then
they're the respective right and left stops of some game whose birthday is bounded by
the birthdays of `x` and `y`. -/
theorem exists_leftGame_rightGame_eq_birthday_eq_of_le_of_player_eq_left_left {x y : Cut}
    [x.Small] [y.Small] (hxp : x.player = .left) (hyp : y.player = .left)
    (hxt : x ≠ ⊤) (h : y ≤ x) :
    ∃ g : Game, leftGame g = x ∧ rightGame g = y ∧
      g.birthday = max (x.birthday + 1) y.birthday := by
  rw [← neg_inj, ← player_neg, Player.neg_left] at hxp hyp
  obtain ⟨g, hgl, hgr, hgb⟩ :=
    exists_leftGame_rightGame_eq_birthday_eq_of_le_of_player_eq_right_right hyp hxp
      (by simpa [neg_eq_iff_eq_neg] using hxt) (Cut.neg_le_neg_iff.2 h)
  exact ⟨-g, by simp [hgr], by simp [hgl], by simp [hgb, max_comm]⟩

/-- If `y ≤ x` are small cuts, with `x` a left cut and `y` a right cut other than `⊤` and `⊥`, then
they're the respective right and left stops of some game whose birthday is bounded by
the birthdays of `x` and `y`. -/
theorem exists_leftGame_rightGame_eq_birthday_eq_of_le_of_player_eq_left_right {x y : Cut}
    [x.Small] [y.Small] (hxp : x.player = .left) (hyp : y.player = .right)
    (hxt : x ≠ ⊤) (hyb : y ≠ ⊥) (h : y ≤ x) :
    ∃ g : Game, leftGame g = x ∧ rightGame g = y ∧ g.birthday = max x.birthday y.birthday + 1 := by
  obtain ⟨srl, -, rfl, hxb⟩ :=
    exists_leftGame_rightGame_eq_birthday_eq_of_le_of_player_eq_right_left
      (player_rightSurreal (simplestBtwn (lt_top_iff_ne_top.2 hxt))) hxp
      ((le_leftSurreal_iff.2 (fits_simplestBtwn _).1).trans (leftSurreal_le_rightSurreal _))
  rw [birthday_rightSurreal, max_eq_right (Order.add_one_le_of_lt
    (birthday_simplestBtwn_lt_left hxp _))] at hxb
  obtain ⟨srl, rfl, hsrlb⟩ := srl.birthday_eq_iGameBirthday
  obtain ⟨srr, rfl, -, hyb⟩ :=
    exists_leftGame_rightGame_eq_birthday_eq_of_le_of_player_eq_right_left
      hyp (player_leftSurreal (simplestBtwn (bot_lt_iff_ne_bot.2 hyb)))
      ((leftSurreal_le_rightSurreal _).trans (rightSurreal_le_iff.2 (fits_simplestBtwn _).2))
  rw [birthday_leftSurreal, max_eq_left (Order.add_one_le_of_lt
    (birthday_simplestBtwn_lt_right hyp _))] at hyb
  obtain ⟨srr, rfl, hsrrb⟩ := srr.birthday_eq_iGameBirthday
  let zr := !{{srl} | {srr}}
  have hzl : supLeft zr = rightGame (.mk srl) := by
    unfold zr supLeft
    simp
  have hzr : infRight zr = leftGame (.mk srr) := by
    unfold zr infRight
    simp
  have hgl : leftGame (Game.mk zr) = rightGame (.mk srl) := by
    rw [← hzl]
    apply leftGame_eq_supLeft_of_le
    rwa [hzl, hzr]
  have hgr : rightGame (Game.mk zr) = leftGame (.mk srr) := by
    rw [← hzr]
    apply rightGame_eq_infRight_of_le
    rwa [hzl, hzr]
  have hgs : Game.mk zr ∉ Set.range Surreal.toGame := by
    rwa [← rightGame_le_leftGame_iff, hgr, hgl]
  refine ⟨Game.mk zr, hgl, hgr, le_antisymm ?_ (Order.add_one_le_of_lt ?_)⟩
  · grw [Game.birthday_mk_le, IGame.birthday_ofSets, ← hxb, ← hyb, ← hsrlb, ← hsrrb]
    simp_rw [WithTop.coe_max, WithTop.coe_sSup' (NatOrdinal.bddAbove_of_small _),
      Set.image_singleton, WithTop.coe_add_one, sSup_singleton, max_add]
    rfl
  · grw [← hgl, ← hgr]
    apply max_lt
    · apply birthday_leftGame_lt_of_notMem_of_player_eq hgs
      simp_rw [hgl, hxp]
    · apply birthday_rightGame_lt_of_notMem_of_player_eq hgs
      simp_rw [hgr, hyp]

/-- If `y ≤ x` are small cuts, other than `⊤` and `⊥`, then
they're the respective right and left stops of some game whose birthday is bounded by
the birthdays of `x` and `y`. -/
theorem exists_leftGame_rightGame_eq_birthday_le_of_le {x y : Cut} [x.Small] [y.Small]
    (hxt : x ≠ ⊤) (hyb : y ≠ ⊥) (h : y ≤ x) :
    ∃ g : Game, leftGame g = x ∧ rightGame g = y ∧ g.birthday ≤ max x.birthday y.birthday + 1 := by
  cases hx : x.player <;> cases hy : y.player
  · obtain ⟨g, hgl, hgr, hgb⟩ :=
      exists_leftGame_rightGame_eq_birthday_eq_of_le_of_player_eq_left_left hx hy hxt h
    refine ⟨g, hgl, hgr, ?_⟩
    rw [hgb, max_add]
    apply max_le_max_left
    exact Order.le_add_one y.birthday
  · obtain ⟨g, hgl, hgr, hgb⟩ :=
      exists_leftGame_rightGame_eq_birthday_eq_of_le_of_player_eq_left_right hx hy hxt hyb h
    exact ⟨g, hgl, hgr, hgb.le⟩
  · obtain ⟨g, hgl, hgr, hgb⟩ :=
      exists_leftGame_rightGame_eq_birthday_eq_of_le_of_player_eq_right_left hx hy h
    refine ⟨g, hgl, hgr, ?_⟩
    rw [hgb]
    exact Order.le_add_one (max x.birthday y.birthday)
  · obtain ⟨g, hgl, hgr, hgb⟩ :=
      exists_leftGame_rightGame_eq_birthday_eq_of_le_of_player_eq_right_right hx hy hyb h
    refine ⟨g, hgl, hgr, ?_⟩
    rw [hgb, max_add]
    apply max_le_max_right
    exact Order.le_add_one x.birthday

end Surreal.Cut

/-! ### Canonical forms -/

namespace IGame

theorem IsUnreversed.gameBirthday_eq {x : IGame} [Numeric x] (hx : IsUnreversed x) :
    Game.birthday (.mk x) = x.birthday := by
  rw [← Surreal.toGame_mk x, Surreal.birthday_toGame, hx.surrealBirthday_eq]

end IGame
end

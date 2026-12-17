/-
Copyright (c) 2025 Aaron Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Liu
-/
module

public import CombinatorialGames.SignExpansion.Simplicity
public import CombinatorialGames.Surreal.Birthday.Basic

import CombinatorialGames.Surreal.Cut.Basic
import Mathlib.Algebra.Order.Group.OrderIso

/-!
# Sign expansions

In this file we define the correspondence between surreals and sign expansions. This map can be
uniquely characterized as the order-preserving map such that every surreal gets mapped to a sign
sequence whose length equals its birthday.
-/

universe u

public noncomputable section

theorem cmp_eq_cmp_of_notMem_Icc {α : Type*} [LinearOrder α]
    {x y z : α} (hxy : x ≤ y) (hz : z ∉ Set.Icc x y) : cmp x z = cmp y z := by
  obtain hzx | hyz : z < x ∨ y < z := by grind
  · rw [hzx.cmp_eq_gt, (hzx.trans_le hxy).cmp_eq_gt]
  · have := hxy.trans_lt hyz
    rw [hyz.cmp_eq_lt, (hxy.trans_lt hyz).cmp_eq_lt]

-- TODO: should we have a `LinearOrder Ordering` instance?
theorem cmp_lt_cmp_of_mem_Icc {α : Type*} [LinearOrder α]
    {x y z : α} (hxy : x < y) (hz : z ∈ Set.Icc x y) :
    SignType.orderingEquiv.symm (cmp x z) < SignType.orderingEquiv.symm (cmp y z) := by
  obtain rfl | hxz := hz.1.eq_or_lt
  · simpa
  obtain rfl | hzy := hz.2.eq_or_lt
  · simpa
  rw [hxz.cmp_eq_lt, hzy.cmp_eq_gt]
  simp

open Surreal IGame SignExpansion
namespace Surreal

/-! ## "Truncate" a surreal -/

/-- The truncation of a surreal to an ordinal `o` is the unique surreal `trunc o x`
with `birthday (trunc o x) ≤ o` which compares the same to every `y` with `birthday y < o`. -/
def trunc (o : NatOrdinal.{u}) : Surreal.{u} →o Surreal.{u} where
  toFun x := !{fun p => {y | y.birthday < o} ∩ {s | p.LT s x}}'
    (fun u hu v hv => hu.2.trans hv.2)
  monotone' := by
    apply id
    intro x y hxy
    rw [Surreal.ofSets_le_ofSets_iff']
    constructor
    · intro z hz
      apply Surreal.lt_ofSets_of_mem_left'
      exact ⟨hz.1, hz.2.trans_le hxy⟩
    · intro z hz
      apply Surreal.ofSets_lt_of_mem_right'
      exact ⟨hz.1, hxy.trans_lt hz.2⟩

theorem birthday_trunc_le (o : NatOrdinal.{u}) (x : Surreal.{u}) :
    (trunc o x).birthday ≤ o := by
  rw [trunc, OrderHom.coe_mk]
  apply birthday_ofSets_le'.trans
  apply csSup_le'
  rw [mem_upperBounds, Set.forall_mem_image, Set.forall_mem_iUnion]
  intro p y hy
  exact Order.add_one_le_of_lt hy.1

@[simp]
theorem trunc_eq_self {x : Surreal.{u}} {o : NatOrdinal.{u}} :
    x.trunc o = x ↔ x.birthday ≤ o := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine le_of_not_gt fun ho => ne_of_lt ?_ (congrArg birthday h)
    exact (x.birthday_trunc_le o).trans_lt ho
  · rw [trunc, OrderHom.coe_mk]
    apply Surreal.ofSets_eq_of_forall_birthday_le
    · simp
    · intro z hz
      by_contra! hbb
      obtain hzx | hxz := lt_or_gt_of_ne (ne_of_apply_ne birthday hbb.ne)
      · exact (hz left z ⟨hbb.trans_le h, hzx⟩).false
      · exact (hz right z ⟨hbb.trans_le h, hxz⟩).false

@[simp] alias ⟨_, trunc_of_birthday_le⟩ := trunc_eq_self

theorem trunc_birthday_self {x : Surreal.{u}} :
    x.trunc x.birthday = x := by simp

private theorem trunc_lt_of_lt {x y : Surreal.{u}} {o : NatOrdinal.{u}}
    (hy : y.birthday < o) (hxy : x < y) : x.trunc o < y := by
  rw [trunc, OrderHom.coe_mk]
  apply ofSets_lt_of_mem_right'
  exact ⟨hy, hxy⟩

private theorem lt_trunc_of_lt {x y : Surreal.{u}} {o : NatOrdinal.{u}}
    (hy : y.birthday < o) (hxy : y < x) : y < x.trunc o := by
  rw [trunc, OrderHom.coe_mk]
  apply lt_ofSets_of_mem_left'
  exact ⟨hy, hxy⟩

@[grind =]
theorem trunc_lt_iff_lt {x y : Surreal.{u}} {o : NatOrdinal.{u}}
    (hy : y.birthday < o) : x.trunc o < y ↔ x < y := by
  obtain h | rfl | h := lt_trichotomy x y
  · exact iff_of_true (trunc_lt_of_lt hy h) h
  · exact iff_of_false (trunc_of_birthday_le hy.le).not_lt (lt_irrefl _)
  · exact iff_of_false (lt_trunc_of_lt hy h).not_gt h.not_gt

@[grind =]
theorem lt_trunc_iff_lt {x y : Surreal.{u}} {o : NatOrdinal.{u}}
    (hy : y.birthday < o) : y < x.trunc o ↔ y < x := by
  obtain h | rfl | h := lt_trichotomy x y
  · exact iff_of_false (trunc_lt_of_lt hy h).not_gt h.not_gt
  · exact iff_of_false (trunc_of_birthday_le hy.le).not_gt (lt_irrefl _)
  · exact iff_of_true (lt_trunc_of_lt hy h) h

theorem trunc_le_iff_le {x y : Surreal.{u}} {o : NatOrdinal.{u}}
    (hy : y.birthday < o) : x.trunc o ≤ y ↔ x ≤ y := by
  simpa using (lt_trunc_iff_lt hy).not

theorem le_trunc_iff_le {x y : Surreal.{u}} {o : NatOrdinal.{u}}
    (hy : y.birthday < o) : y ≤ x.trunc o ↔ y ≤ x := by
  simpa using (trunc_lt_iff_lt hy).not

theorem trunc_eq_of_birthday_le_of_forall_lt_iff
    {x y : Surreal.{u}} {o : NatOrdinal.{u}} (hy : y.birthday ≤ o)
    (hlt : ∀ z, z.birthday < o → ∀ p : Player, p.LT z y ↔ p.LT z x) :
    x.trunc o = y := by
  rw [trunc, OrderHom.coe_mk]
  apply ofSets_eq_of_forall_birthday_le
  · exact fun p z hz ↦ (hlt z hz.1 p).2 hz.2
  · intro z hz
    by_contra! hzb
    obtain hzy | hyz := lt_or_gt_of_ne (ne_of_apply_ne birthday hzb.ne)
    · exact (hz left z ⟨hzb.trans_le hy, (hlt z (hzb.trans_le hy) left).1 hzy⟩).false
    · exact (hz right z ⟨hzb.trans_le hy, (hlt z (hzb.trans_le hy) right).1 hyz⟩).false

theorem trunc_eq_of_birthday_le_of_forall_le_iff
    {x y : Surreal.{u}} {o : NatOrdinal.{u}} (hy : y.birthday ≤ o)
    (hle : ∀ z, z.birthday < o → ∀ p : Player, p.LE z y ↔ p.LE z x) :
    x.trunc o = y := by
  simp_rw [Player.forall_le_iff_le_iff_lt_iff_lt] at hle
  exact trunc_eq_of_birthday_le_of_forall_lt_iff hy hle

@[simp]
theorem birthday_trunc {x : Surreal.{u}} {o : NatOrdinal.{u}} :
    (x.trunc o).birthday = min x.birthday o := by
  obtain h | h := le_total x.birthday o
  · rw [trunc_of_birthday_le h, min_eq_left h]
  rw [min_eq_right h]
  apply (birthday_trunc_le o x).antisymm
  contrapose! h
  refine lt_of_eq_of_lt (congrArg birthday ?_) h
  apply le_antisymm
  · rw [← trunc_le_iff_le h]
  · rw [← le_trunc_iff_le h]

theorem trunc_trunc {x : Surreal.{u}} {o₁ o₂ : NatOrdinal.{u}} :
    (x.trunc o₁).trunc o₂ = x.trunc (min o₁ o₂) := by
  refine (trunc_eq_of_birthday_le_of_forall_lt_iff ?_ ?_).symm
  · grw [birthday_trunc, birthday_trunc, min_le_right x.birthday o₁]
  · intro z hz p
    cases p <;> dsimp [Player.LT]
    · rw [lt_trunc_iff_lt (hz.trans_le (min_le_right o₁ o₂)),
        lt_trunc_iff_lt (hz.trans_le (min_le_left o₁ o₂))]
    · rw [trunc_lt_iff_lt (hz.trans_le (min_le_right o₁ o₂)),
        trunc_lt_iff_lt (hz.trans_le (min_le_left o₁ o₂))]

@[simp]
theorem trunc_neg (o : NatOrdinal) (x : Surreal) : trunc o (-x) = -trunc o x := by
  apply trunc_eq_of_birthday_le_of_forall_le_iff
  · simp
  · intro z hz p
    cases p <;> dsimp [Player.LE]
    · rw [le_neg, trunc_le_iff_le (by simpa), le_neg]
    · rw [neg_le, le_trunc_iff_le (by simpa), neg_le]

@[simp]
theorem trunc_natOrdinal (o a : NatOrdinal) : trunc o a = min o a := by
  apply trunc_eq_of_birthday_le_of_forall_le_iff
  · rw [birthday_toSurreal]
    exact min_le_left ..
  · simp_rw [Player.forall, Player.LE, map_inf, min_le_iff, le_min_iff,
      or_iff_right_iff_imp, and_iff_right_iff_imp]
    intro z hzo
    constructor
    · intro hza
      grw [le_toSurreal_birthday z, hzo]
    · intro hoz
      contrapose! hzo
      grw [← NatOrdinal.toSurreal.le_iff_le, hoz, le_toSurreal_birthday z]

/-! ## Surreals to sign expansions -/

/-- To every surreal is associated a unique sign expansion, which can be seen as
a sequence of directions along an ordinal-depth complete binary tree.
The `o`'th term of this sign sequence is `+` if `trunc o x < x`,
`-` if `x < trunc o x`, and `0` if `trunc o x = x`. -/
def toSignExpansion : Surreal.{u} ↪o SignExpansion :=
  .ofStrictMono (fun x =>
    { sign i := SignType.orderingEquiv.symm (cmp x (x.trunc i))
      isUpperSet_preimage_singleton_zero' := by
        apply id
        intro a b hab ha
        rw [Set.mem_preimage, Set.mem_singleton_iff, SignType.orderingEquiv_symm_eq_zero_iff,
          cmp_eq_eq_iff, eq_comm, trunc_eq_self] at ha ⊢
        exact ha.trans hab }) fun x y hxy => by
    have cxy : Cut.leftSurreal x < Cut.rightSurreal y := by simpa using hxy.le
    let c := Cut.simplestBtwn cxy
    have hc : c ∈ Set.Icc x y := Cut.fits_simplestBtwn cxy
    have hdcc (d : Surreal) (hd : d.birthday < c.birthday) : d ∉ Set.Icc x y := by
      contrapose! hd
      apply Cut.birthday_simplestBtwn_le_of_fits
      exact hd
    have hcxy (j : NatOrdinal) (hj : j ≤ c.birthday)
        (z : Surreal) (hz : z ∈ Set.Icc x y) : z.trunc j = c.trunc j := by
      apply trunc_eq_of_birthday_le_of_forall_lt_iff (birthday_trunc_le j c)
      grind
    rw [lt_iff_toLex]
    refine ⟨c.birthday, fun j hj => ?_, ?_⟩ <;> dsimp
    · rw [hcxy j hj.le x (Set.left_mem_Icc.2 hxy.le), hcxy j hj.le y (Set.right_mem_Icc.2 hxy.le)]
      congr 1
      exact cmp_eq_cmp_of_notMem_Icc hxy.le (hdcc _ ((birthday_trunc_le j c).trans_lt hj))
    · rw [hcxy _ le_rfl x (Set.left_mem_Icc.2 hxy.le), hcxy _ le_rfl y (Set.right_mem_Icc.2 hxy.le)]
      apply cmp_lt_cmp_of_mem_Icc hxy
      simpa

theorem toSignExpansion_apply (x : Surreal.{u}) (o : NatOrdinal.{u}) :
    toSignExpansion x o = SignType.orderingEquiv.symm (cmp x (x.trunc o)) := (rfl)

theorem toSignExpansion_eq_neg_one_iff {x : Surreal.{u}} {o : NatOrdinal.{u}} :
    toSignExpansion x o = -1 ↔ x < x.trunc o := by
  rw [toSignExpansion_apply, SignType.orderingEquiv_symm_eq_neg_one_iff, cmp_eq_lt_iff]

theorem toSignExpansion_eq_zero_iff {x : Surreal.{u}} {o : NatOrdinal.{u}} :
    toSignExpansion x o = 0 ↔ x.trunc o = x := by
  rw [toSignExpansion_apply, SignType.orderingEquiv_symm_eq_zero_iff, cmp_eq_eq_iff, eq_comm]

theorem toSignExpansion_eq_one_iff {x : Surreal.{u}} {o : NatOrdinal.{u}} :
    toSignExpansion x o = 1 ↔ x.trunc o < x := by
  rw [toSignExpansion_apply, SignType.orderingEquiv_symm_eq_one_iff, cmp_eq_gt_iff]

@[simp]
theorem length_toSignExpansion (x : Surreal.{u}) :
    (toSignExpansion x).length = x.birthday := by
  apply eq_of_forall_ge_iff
  intro c
  cases c with
  | top => simp
  | coe c =>
    rw [← apply_eq_zero, toSignExpansion_eq_zero_iff, trunc_eq_self, WithTop.coe_le_coe]

@[simp]
theorem toSignExpansion_trunc {x : Surreal.{u}} {o : NatOrdinal.{u}} :
    toSignExpansion (x.trunc o) = (toSignExpansion x).trunc o := by
  ext o'
  obtain h | h := lt_or_ge o' o
  · rw [toSignExpansion_apply, trunc_trunc, min_eq_right_of_lt h,
      trunc_apply_of_coe_lt (WithTop.coe_lt_coe.2 h), toSignExpansion_apply]
    simp_rw [SignType.orderingEquiv_symm_cmp, sign_apply, sub_pos, sub_neg,
      lt_trunc_iff_lt ((birthday_trunc_le o' x).trans_lt h),
      trunc_lt_iff_lt ((birthday_trunc_le o' x).trans_lt h)]
  · rw [trunc_apply_of_le_coe (WithTop.coe_le_coe.2 h), apply_eq_zero,
      length_toSignExpansion, WithTop.coe_le_coe]
    exact (birthday_trunc_le o x).trans h

@[simp]
instance small_toSignExpansion (x : Surreal) : (toSignExpansion x).Small :=
  small_iff_length_lt_top.2 (by simp)

@[simp]
theorem toSignExpansion_neg (x : Surreal) : toSignExpansion (-x) = -toSignExpansion x := by
  ext o
  rw [neg_apply, toSignExpansion_apply, toSignExpansion_apply]
  simp_rw [SignType.orderingEquiv_symm_cmp, ← neg_add', Left.sign_neg]
  simp [sub_eq_add_neg]

@[simp]
theorem toSignExpansion_natOrdinal (o : NatOrdinal) : toSignExpansion o = o := by
  ext a
  rw [toSignExpansion_apply]
  aesop

@[simp]
theorem toSignExpansion_natCast (n : ℕ) : toSignExpansion n = n := by
  simpa using toSignExpansion_natOrdinal n

@[simp]
theorem toSignExpansion_intCast (n : ℤ) : toSignExpansion n = n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

@[simp]
theorem toSignExpansion_zero : toSignExpansion 0 = 0 := by
  simpa using toSignExpansion_natCast 0

@[simp]
theorem toSignExpansion_one : toSignExpansion 1 = 1 := by
  simpa using toSignExpansion_natCast 1

-- TODO: reprove this by giving an explicit inverse function.
theorem range_toSignExpansion : Set.range toSignExpansion.{u} = .ofPred SignExpansion.Small := by
  apply subset_antisymm
  · simp [Set.range_subset_iff]
  · intro f hf
    rw [Set.mem_ofPred, small_iff_length_ne_top, WithTop.ne_top_iff_exists] at hf
    obtain ⟨l, hl⟩ := hf
    rw [Set.mem_range]
    induction l using WellFoundedLT.induction generalizing f with | ind l ih
    replace ih (f : SignExpansion) (hl : f.length < l) :=
      ih (f.length.untop (ne_top_of_lt hl))
        ((WithTop.untop_lt_iff _).2 hl) (WithTop.coe_untop _ _)
    choose u hu using ih
    let g : IGame := !{fun p => {s : IGame.{u} | s.birthday < l} ∩
      {s | ∃ _ : s.Numeric, p.LT (toSignExpansion (.mk s)) f}}
    have hgn : g.Numeric := by
      rw [numeric_def]
      refine ⟨fun y hy z hz => ?_, fun p y hy => ?_⟩
      · rw [moves_ofSets] at hy hz
        exact (@mk_lt_mk y z hy.2.1 hz.2.1).mp (toSignExpansion.lt_iff_lt.1 (hy.2.2.trans hz.2.2))
      · rw [moves_ofSets] at hy
        exact hy.2.1
    have hgo : g.birthday ≤ l := by
      rw [birthday_le_iff]
      intro p m hm
      rw [moves_ofSets, Set.mem_inter_iff, Set.mem_ofPred] at hm
      exact hm.left
    refine ⟨Surreal.mk g, ?_⟩
    ext o
    induction o using WellFoundedLT.induction with | ind o ih
    obtain ⟨k, nk, hkg, hkb⟩ := birthday_eq_iGameBirthday ((Surreal.mk g).trunc o)
    cases hfo : f o with
    | zero =>
      rw [toSignExpansion_eq_zero_iff, trunc_eq_self]
      apply ((birthday_mk_le g).trans hgo).trans
      rw [← WithTop.coe_le_coe, hl, ← apply_eq_zero, hfo]
    | neg_one =>
      rw [toSignExpansion_eq_neg_one_iff, ← hkg, mk_lt_mk]
      apply Numeric.lt_right
      rw [moves_ofSets, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_ofPred]
      refine ⟨(hkb.trans_le (birthday_trunc_le o (Surreal.mk g))).trans_lt ?_, nk, ?_⟩
      · rw [← WithTop.coe_lt_coe, hl, ← not_le, ← apply_eq_zero, hfo]
        decide
      · rw [hkg]
        refine ⟨o, fun j hj => ?_, ?_⟩
        · simp [← ih j hj, trunc_apply_of_coe_lt (WithTop.coe_lt_coe.2 hj)]
        · simp [hfo, trunc_apply_of_le_coe le_rfl]
    | one =>
      rw [toSignExpansion_eq_one_iff, ← hkg, mk_lt_mk]
      apply Numeric.left_lt
      rw [moves_ofSets, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_ofPred]
      refine ⟨(hkb.trans_le (birthday_trunc_le o (Surreal.mk g))).trans_lt ?_, nk, ?_⟩
      · rw [← WithTop.coe_lt_coe, hl, ← not_le, ← apply_eq_zero, hfo]
        decide
      · rw [hkg]
        refine ⟨o, fun j hj => ?_, ?_⟩
        · simp [← ih j hj, trunc_apply_of_coe_lt (WithTop.coe_lt_coe.2 hj)]
        · simp [hfo, trunc_apply_of_le_coe le_rfl]

theorem mem_range_toSignExpansion (x : SignExpansion) [x.Small] :
    x ∈ Set.range toSignExpansion := by
  rwa [range_toSignExpansion]

end Surreal

/-! ### Sign expansions to games -/

namespace SignExpansion
open Set

def toIGame (x : SignExpansion.{u}) [x.Small] : IGame.{u} :=
  !{fun p ↦ range fun o : (Iio (Small.length x) ∩ {o | p.LT (x ↾ o) x} :) ↦ toIGame (x ↾ o)}
termination_by wellFounded_lt.wrap x.length
decreasing_by all_goals aesop

theorem toIGame_trunc_mem_moves_toIGame {x : SignExpansion} [x.Small] {o : WithTop NatOrdinal}
    (ho : o < x.length) {p : Player} (hp : p.LT (x ↾ o) x) :
    toIGame (x ↾ o) ∈ (toIGame x).moves p := by
  cases o with
  | top => simp at ho
  | coe o =>
    conv_lhs => rw [toIGame, moves_ofSets]
    aesop

theorem toIGame_trunc_mem_moves_toIGame_trunc {x : SignExpansion} [x.Small]
    {a b : WithTop NatOrdinal} (ha : b ≤ x.length) (hab : a < b)
    {p : Player} (hp : p.LT (x ↾ a) (x ↾ b)) :
    toIGame (x ↾ a) ∈ (toIGame (x ↾ b)).moves p := by
  conv_rhs => rw! [← min_eq_right hab.le, ← trunc_trunc_eq]
  apply toIGame_trunc_mem_moves_toIGame
  · simpa using ⟨hab.trans_le ha, hab⟩
  · simpa [hab.le]

theorem toIGame_mem_moves_toIGame_of_simplicity {x y : SignExpansion} [x.Small] {p : Player}
    (hxy : Simplicity.of y ≤ Simplicity.of x) (hp : p.LT y x) :
    haveI := Small.of_simplicity_le hxy
    toIGame y ∈ (toIGame x).moves p := by
  obtain hxy | hxy' := Simplicity.eq_or_length_lt_of_le hxy
  · rw [EmbeddingLike.apply_eq_iff_eq] at hxy
    rw [hxy] at hp
    cases Player.lt_irrefl hp
  · rw [Simplicity.of_le_of] at hxy
    rw! [← hxy] at hp ⊢
    refine toIGame_trunc_mem_moves_toIGame ?_ hp
    simpa using hxy'

theorem toIGame_mem_moves_toIGame_of_simplicity' {x y : SignExpansion} [x.Small] {p : Player}
    (hxy : Simplicity.of y < Simplicity.of x) (hp : p.LE y x) :
    haveI := Small.of_simplicity_le hxy.le
    toIGame y ∈ (toIGame x).moves p := by
  obtain hp | rfl := Player.le_iff_lt_or_eq.1 hp
  · exact toIGame_mem_moves_toIGame_of_simplicity hxy.le hp
  · cases hxy.false

@[simp]
theorem forall_mem_moves_toIGame {x : SignExpansion} [x.Small] {p : Player} {P : IGame → Prop} :
    (∀ y ∈ x.toIGame.moves p, P y) ↔ ∀ o < x.length, p.LT (x ↾ o) x → P (toIGame (x ↾ o)) := by
  conv_lhs => rw [toIGame]
  simp [WithTop.forall]

@[simp]
theorem exists_mem_moves_toIGame {x : SignExpansion} [x.Small] {p : Player} {P : IGame → Prop} :
    (∃ y ∈ x.toIGame.moves p, P y) ↔ ∃ o < x.length, p.LT (x ↾ o) x ∧ P (toIGame (x ↾ o)) := by
  conv_lhs => rw [toIGame]
  simp [WithTop.exists]
  tauto

instance numeric_toIGame (x : SignExpansion) [x.Small] : (toIGame x).Numeric := by
  rw [numeric_def]
  simp_rw [forall_mem_moves_toIGame]
  constructor
  · intro a ha hxa b hb hxb
    obtain hab | rfl | hba := lt_trichotomy a b
    · have := numeric_toIGame (x ↾ b)
      exact Numeric.left_lt <| toIGame_trunc_mem_moves_toIGame_trunc hb.le hab <| hxa.trans hxb
    · cases hxa.asymm hxb
    · have := numeric_toIGame (x ↾ a)
      exact Numeric.lt_right <| toIGame_trunc_mem_moves_toIGame_trunc ha.le hba <| hxa.trans hxb
  · intro p o ho hx
    exact numeric_toIGame _
termination_by wellFounded_lt.wrap x.length
decreasing_by all_goals simpa

private theorem toIGame_strictMono' :
    StrictMono fun x : Subtype SignExpansion.Small ↦ @toIGame x.val x.prop := by
  intro ⟨x, _⟩ ⟨y, _⟩ h
  rw [Subtype.mk_lt_mk] at h
  have ⟨H₁, H₂⟩ := inf_mem_Icc_of_le h.le
  obtain H₁ | H₁ := H₁.eq_or_lt
  · rw! [H₁]
    refine Numeric.left_lt <| toIGame_mem_moves_toIGame_of_simplicity ?_ ?_
    · simp
    · simpa [← H₁]
  obtain H₂ | H₂ := H₂.eq_or_lt
  · rw! [← H₂]
    refine Numeric.lt_right <| toIGame_mem_moves_toIGame_of_simplicity ?_ ?_
    · simp
    · simpa [H₂]
  have : (Simplicity.val (Simplicity.of x ⊓ Simplicity.of y)).Small :=
    Small.of_simplicity_le (y := y) (by simp)
  trans toIGame <| Simplicity.val (Simplicity.of x ⊓ Simplicity.of y)
  · refine Numeric.lt_right <| toIGame_mem_moves_toIGame_of_simplicity ?_ ?_
    · simp
    · simpa
  · refine Numeric.left_lt <| toIGame_mem_moves_toIGame_of_simplicity ?_ ?_
    · simp
    · simpa

theorem toIGame_strictMono {x y : SignExpansion} [hx : x.Small] [hy : y.Small] (h : x < y) :
    toIGame x < toIGame y :=
  @toIGame_strictMono' ⟨x, hx⟩ ⟨y, hy⟩ h

theorem toIGame_monotone {x y : SignExpansion} [hx : x.Small] [hy : y.Small] (h : x ≤ y) :
    toIGame x ≤ toIGame y :=
  @toIGame_strictMono'.monotone _ _ _ _ _ ⟨x, hx⟩ ⟨y, hy⟩ h

@[simp]
theorem toIGame_le_toIGame_iff {x y : SignExpansion} [hx : x.Small] [hy : y.Small] :
    toIGame x ≤ toIGame y ↔ x ≤ y :=
  @toIGame_strictMono'.le_iff_le _ _ _ _ _ ⟨x, hx⟩ ⟨y, hy⟩

@[simp]
theorem toIGame_lt_toIGame_iff {x y : SignExpansion} [hx : x.Small] [hy : y.Small] :
    toIGame x < toIGame y ↔ x < y :=
  @toIGame_strictMono'.lt_iff_lt _ _ _ _ _ ⟨x, hx⟩ ⟨y, hy⟩

@[simp]
theorem toIGame_equiv_toIGame_iff {x y : SignExpansion} [hx : x.Small] [hy : y.Small] :
    toIGame x ≈ toIGame y ↔ x = y := by
  simp [AntisymmRel, antisymm_iff]

@[simp]
theorem toIGame_inj {x y : SignExpansion} [hx : x.Small] [hy : y.Small] :
    toIGame x = toIGame y ↔ x = y := by
  simpa using @toIGame_strictMono'.injective.eq_iff _ _ _ ⟨x, hx⟩ ⟨y, hy⟩

@[simp]
theorem birthday_toIGame (x : SignExpansion) [x.Small] :
    x.toIGame.birthday = Small.length x := by
  apply le_antisymm
  · simp_rw [birthday_le_iff, forall_mem_moves_toIGame]
    intro p o ho hp
    rw [birthday_toIGame]
    simpa
  · apply le_of_forall_lt
    intro o ho
    rw [← min_eq_right ho.le, ← Small.length_trunc, ← birthday_toIGame]
    obtain hox | hox | hxo := lt_trichotomy (x ↾ o) x
    · exact birthday_lt_of_mem_moves <|
        toIGame_trunc_mem_moves_toIGame (p := left) (by simpa using ho) hox
    · contrapose! ho
      simpa using hox
    · exact birthday_lt_of_mem_moves <|
        toIGame_trunc_mem_moves_toIGame (p := right) (by simpa using ho) hxo
termination_by wellFounded_lt.wrap x.length
decreasing_by
  · simpa
  · simpa using ho

/-! ### Sign expansions to surreals -/

def toSurreal (x : SignExpansion) [x.Small] : Surreal :=
  .mk x.toIGame

@[simp]
theorem mk_toIGame (x : SignExpansion) [x.Small] : .mk x.toIGame = x.toSurreal :=
  (rfl)

theorem toSurreal_strictMono {x y : SignExpansion} [x.Small] [y.Small] (h : x < y) :
    toSurreal x < toSurreal y :=
  toIGame_strictMono h

theorem toSurreal_monotone {x y : SignExpansion} [x.Small] [y.Small] (h : x ≤ y) :
    toSurreal x ≤ toSurreal y :=
  toIGame_monotone h

@[simp]
theorem toSurreal_le_toSurreal_iff {x y : SignExpansion} [x.Small] [y.Small] :
    toSurreal x ≤ toSurreal y ↔ x ≤ y :=
  toIGame_le_toIGame_iff

@[simp]
theorem toSurreal_lt_toSurreal_iff {x y : SignExpansion} [x.Small] [y.Small] :
    toSurreal x < toSurreal y ↔ x < y :=
  toIGame_lt_toIGame_iff

@[simp]
theorem toSurreal_inj {x y : SignExpansion} [x.Small] [y.Small] :
    toSurreal x = toSurreal y ↔ x = y := by
  simp [le_antisymm_iff]

@[simp]
theorem cmp_toSurreal {x y : SignExpansion} [x.Small] [y.Small] :
    cmp (toSurreal x) (toSurreal y) = cmp x y := by
  obtain h | rfl | h := lt_trichotomy x y
  · rw [h.cmp_eq_lt, (toSurreal_strictMono h).cmp_eq_lt]
  · simp
  · rw [h.cmp_eq_gt, (toSurreal_strictMono h).cmp_eq_gt]

@[simp]
theorem birthday_toSurreal (x : SignExpansion) [x.Small] :
    x.toSurreal.birthday = Small.length x := by
  -- This is because `x.toIGame` is undominated.
  sorry

private theorem toSurreal_def (x : SignExpansion) [x.Small] : x.toSurreal =
    !{fun p ↦ range fun o : (Iio (Small.length x) ∩ {o | p.LT (x ↾ o) x} :) ↦ toSurreal (x ↾ o)}'(by
      rintro x ⟨⟨a, ha, ha'⟩, rfl⟩ y ⟨⟨b, hb, hb'⟩, rfl⟩
      simpa using ha'.trans hb'
    ) := by
  rw! [toSurreal, toIGame, Surreal.mk_ofSets']
  congr
  ext
  simp

theorem toSurreal_eq_of_birthday_le_of_forall_lt_iff
    {x : SignExpansion} [x.Small] {y : Surreal} (hxy : y.birthday ≤ x.length)
    (hlt : ∀ o : NatOrdinal, o < x.length →
      ∀ p : Player, p.LT (toSurreal (x ↾ o)) y ↔ p.LT (x ↾ o) x) :
    toSurreal x = y := by
  rw [toSurreal_def]
  apply ofSets_eq_of_forall_birthday_le
  · rintro p z ⟨⟨a, ha, ha'⟩, rfl⟩
    rwa [hlt _ (by simpa using ha)]
  · intro z hz
    sorry


@[simp]
theorem _root_.Surreal.toSurreal_toSignExpansion (x : Surreal) :
    x.toSignExpansion.toSurreal = x := by
  rw [toSurreal_def]
  apply ofSets_eq_of_forall_birthday_le
  · rintro p z ⟨⟨a, ha, ha'⟩, rfl⟩
    dsimp
    rw! [← toSignExpansion_trunc, toSurreal_toSignExpansion]
    cases p <;>
    · dsimp [Player.LT]
      rwa [← toSignExpansion.lt_iff_lt, toSignExpansion_trunc]
  · intro y H
    contrapose! H
    
termination_by x.birthday
decreasing_by
  · simpa using ha

#exit
@[simp]
theorem toSurreal_trunc (x : SignExpansion) [x.Small] (o : NatOrdinal) :
    (x ↾ o).toSurreal = x.toSurreal.trunc o := by
  refine (trunc_eq_of_birthday_le_of_forall_le_iff ?_ ?_ ?_).symm
  · simp
  · intro y hy
    rw [← Surreal.trunc_of_birthday_le hy.le,]
    sorry
  sorry

@[simp]
theorem toSignExpansion_toSurreal {x : SignExpansion} [x.Small] :
    toSignExpansion (toSurreal x) = x := by
  ext o
  rw [toSignExpansion_apply, ← toSurreal_trunc, cmp_toSurreal]
  sorry

end SignExpansion

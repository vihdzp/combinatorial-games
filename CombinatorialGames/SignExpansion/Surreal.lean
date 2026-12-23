/-
Copyright (c) 2025 Aaron Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Liu
-/
module

public import CombinatorialGames.SignExpansion.Basic
public import CombinatorialGames.Surreal.Cut.Basic

/-!
# Sign expansions

In this file we define the correspondence between surreals and sign expansions. This map can be
uniquely characterized as the order-preserving map such that every surreal gets mapped to a sign
sequence whose length equals its birthday.
-/

set_option doc.verso.suggestions true

universe u

public noncomputable section

theorem sign_sub_eq_of_notMem_Icc
    {α : Type*} [LinearOrder α] [AddGroup α] [AddRightMono α]
    {x y z : α} (hxy : x ≤ y) (hz : z ∉ Set.Icc x y)
    : SignType.sign (x - z) = SignType.sign (y - z) := by
  obtain hzx | hyz : z < x ∨ y < z := by grind
  · have := hzx.trans_le hxy
    rw [sign_eq_one_iff.2, sign_eq_one_iff.2] <;> simpa
  · have := hxy.trans_lt hyz
    rw [sign_eq_neg_one_iff.2, sign_eq_neg_one_iff.2] <;> simpa

theorem sign_sub_lt_of_mem_Icc
    {α : Type*} [LinearOrder α] [AddGroup α] [AddRightMono α]
    {x y z : α} (hxy : x < y) (hz : z ∈ Set.Icc x y)
    : SignType.sign (x - z) < SignType.sign (y - z) := by
  obtain rfl | hxz := hz.1.eq_or_lt
  · simpa [sign_eq_one_iff]
  obtain rfl | hzy := hz.2.eq_or_lt
  · simpa [sign_eq_neg_one_iff]
  rw [sign_eq_neg_one_iff.2, sign_eq_one_iff.2]
  · simp
  · simpa
  · simpa

open Surreal IGame SignExpansion
namespace Surreal

/--
The restriction of a surreal {given}`x` to an ordinal {name}`o` is the unique surreal
{lean}`restrict o x` with {lean}`birthday (restrict o x) ≤ o` which compares the same to every
{given}`y` with {lean}`birthday y < o`.

We name this operation "restriction" since it corresponds to {name}`SignExpansion.restrict` when
putting sign expansions and surreals into correspondence.
-/
def restrict (o : NatOrdinal.{u}) : Surreal.{u} →o Surreal.{u} where
  toFun x :=
    !{fun p => {y | y.birthday < o} ∩ {s | p.LT s x}}'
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

theorem birthday_restrict_le (o : NatOrdinal.{u}) (x : Surreal.{u})
    : (restrict o x).birthday ≤ o := by
  rw [restrict, OrderHom.coe_mk]
  apply birthday_ofSets_le'.trans
  apply csSup_le'
  rw [mem_upperBounds, Set.forall_mem_image, Set.forall_mem_iUnion]
  intro p y hy
  exact Order.add_one_le_of_lt hy.1

@[simp]
theorem restrict_eq_self {x : Surreal.{u}} {o : NatOrdinal.{u}}
    : x.restrict o = x ↔ x.birthday ≤ o := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine le_of_not_gt fun ho => ne_of_lt ?_ (congrArg birthday h)
    exact (x.birthday_restrict_le o).trans_lt ho
  · rw [restrict, OrderHom.coe_mk]
    apply Surreal.ofSets_eq_of_forall_birthday_le
    · simp
    · intro z hz
      by_contra! hbb
      obtain hzx | hxz := lt_or_gt_of_ne (ne_of_apply_ne birthday hbb.ne)
      · exact (hz left z ⟨hbb.trans_le h, hzx⟩).false
      · exact (hz right z ⟨hbb.trans_le h, hxz⟩).false

@[simp]
theorem restrict_birthday_self {x : Surreal.{u}} : x.restrict x.birthday = x := by simp

private theorem restrict_lt_of_lt
    {x y : Surreal.{u}} {o : NatOrdinal.{u}} (hy : y.birthday < o) (hxy : x < y)
    : x.restrict o < y := by
  rw [restrict, OrderHom.coe_mk]
  apply ofSets_lt_of_mem_right'
  exact ⟨hy, hxy⟩

private theorem lt_restrict_of_lt
    {x y : Surreal.{u}} {o : NatOrdinal.{u}} (hy : y.birthday < o) (hxy : y < x)
    : y < x.restrict o := by
  rw [restrict, OrderHom.coe_mk]
  apply lt_ofSets_of_mem_left'
  exact ⟨hy, hxy⟩

@[grind =]
theorem restrict_lt_iff_lt {x y : Surreal.{u}} {o : NatOrdinal.{u}} (hy : y.birthday < o)
    : x.restrict o < y ↔ x < y := by
  obtain h | rfl | h := lt_trichotomy x y
  · exact iff_of_true (restrict_lt_of_lt hy h) h
  · exact iff_of_false (restrict_eq_self.2 hy.le).not_lt (lt_irrefl _)
  · exact iff_of_false (lt_restrict_of_lt hy h).not_gt h.not_gt

@[grind =]
theorem lt_restrict_iff_lt {x y : Surreal.{u}} {o : NatOrdinal.{u}} (hy : y.birthday < o)
    : y < x.restrict o ↔ y < x := by
  obtain h | rfl | h := lt_trichotomy x y
  · exact iff_of_false (restrict_lt_of_lt hy h).not_gt h.not_gt
  · exact iff_of_false (restrict_eq_self.2 hy.le).not_gt (lt_irrefl _)
  · exact iff_of_true (lt_restrict_of_lt hy h) h

theorem restrict_le_iff_le {x y : Surreal.{u}} {o : NatOrdinal.{u}} (hy : y.birthday < o)
    : x.restrict o ≤ y ↔ x ≤ y := by
  simpa using (lt_restrict_iff_lt hy).not

theorem le_restrict_iff_le {x y : Surreal.{u}} {o : NatOrdinal.{u}} (hy : y.birthday < o)
    : y ≤ x.restrict o ↔ y ≤ x := by
  simpa using (restrict_lt_iff_lt hy).not

theorem restrict_eq_of_birthday_le_of_forall_lt_gt_iff
    {x y : Surreal.{u}} {o : NatOrdinal.{u}} (hy : y.birthday ≤ o)
    (hlt : ∀ z, z.birthday < o → (y < z ↔ x < z)) (hgt : ∀ z, z.birthday < o → (z < y ↔ z < x))
    : x.restrict o = y := by
  rw [restrict, OrderHom.coe_mk]
  apply ofSets_eq_of_forall_birthday_le
  · intro p z hz
    cases p with
    | left => exact (hgt z hz.1).2 hz.2
    | right => exact (hlt z hz.1).2 hz.2
  · intro z hz
    by_contra! hzb
    obtain hzy | hyz := lt_or_gt_of_ne (ne_of_apply_ne birthday hzb.ne)
    · exact (hz left z ⟨hzb.trans_le hy, (hgt z (hzb.trans_le hy)).1 hzy⟩).false
    · exact (hz right z ⟨hzb.trans_le hy, (hlt z (hzb.trans_le hy)).1 hyz⟩).false

theorem restrict_eq_of_birthday_le_of_forall_le_ge_iff
    {x y : Surreal.{u}} {o : NatOrdinal.{u}} (hy : y.birthday ≤ o)
    (hle : ∀ z, z.birthday < o → (y ≤ z ↔ x ≤ z)) (hge : ∀ z, z.birthday < o → (z ≤ y ↔ z ≤ x))
    : x.restrict o = y :=
  restrict_eq_of_birthday_le_of_forall_lt_gt_iff hy
    (fun z hz => by simpa using (hge z hz).not)
    (fun z hz => by simpa using (hle z hz).not)

@[simp]
theorem birthday_restrict {x : Surreal.{u}} {o : NatOrdinal.{u}}
    : (x.restrict o).birthday = min x.birthday o := by
  obtain h | h := le_total x.birthday o
  · rw [restrict_eq_self.2 h, min_eq_left h]
  rw [min_eq_right h]
  apply (birthday_restrict_le o x).antisymm
  contrapose! h
  refine lt_of_eq_of_lt (congrArg birthday ?_) h
  apply le_antisymm
  · rw [← restrict_le_iff_le h]
  · rw [← le_restrict_iff_le h]

theorem restrict_restrict {x : Surreal.{u}} {o₁ o₂ : NatOrdinal.{u}}
    : (x.restrict o₁).restrict o₂ = x.restrict (min o₁ o₂) := by
  refine (restrict_eq_of_birthday_le_of_forall_lt_gt_iff ?_ ?_ ?_).symm
  · grw [birthday_restrict, birthday_restrict, min_le_right x.birthday o₁]
  · intro z hz
    rw [restrict_lt_iff_lt (hz.trans_le (min_le_right o₁ o₂)),
      restrict_lt_iff_lt (hz.trans_le (min_le_left o₁ o₂))]
  · intro z hz
    rw [lt_restrict_iff_lt (hz.trans_le (min_le_right o₁ o₂)),
      lt_restrict_iff_lt (hz.trans_le (min_le_left o₁ o₂))]

/--
To every surreal {given}`x` is associated a unique sign expansion, which can be seen as a sequence
of directions along an ordinal-depth complete binary tree. The {given}`o`-th term of this sign
sequence is {lit}`1` if {lean}`restrict o x < x`, {lit}`-1` if {lean}`x < restrict o x`, and
{lit}`0` if {lean}`restrict o x = x`.
-/
def toSignExpansion : Surreal.{u} ↪o SignExpansion :=
  .ofStrictMono
    (fun x => {
      sign i := .sign (x - x.restrict i)
      isUpperSet_preimage_singleton_zero' := by
        apply id
        intro a b hab ha
        rw [Set.mem_preimage, Set.mem_singleton_iff, sign_eq_zero_iff, sub_eq_zero, eq_comm,
            restrict_eq_self]
          at ha ⊢
        exact ha.trans hab
    })
    fun x y hxy => by
      have cxy : Cut.leftSurreal x < Cut.rightSurreal y := by simpa using hxy.le
      let c := Cut.simplestBtwn cxy
      have hc : c ∈ Set.Icc x y := Cut.fits_simplestBtwn cxy
      have hdcc (d : Surreal) (hd : d.birthday < c.birthday) : d ∉ Set.Icc x y := by
        contrapose! hd
        apply Cut.birthday_simplestBtwn_le_of_fits
        exact hd
      have hcxy (j : NatOrdinal) (hj : j ≤ c.birthday) (z : Surreal) (hz : z ∈ Set.Icc x y)
          : z.restrict j = c.restrict j := by
        apply restrict_eq_of_birthday_le_of_forall_lt_gt_iff (birthday_restrict_le j c) <;> grind
      rw [lt_iff_toLex]
      refine ⟨c.birthday, fun j hj => ?_, ?_⟩ <;> dsimp
      · rw [hcxy j hj.le x (Set.left_mem_Icc.2 hxy.le), hcxy j hj.le y (Set.right_mem_Icc.2 hxy.le)]
        exact sign_sub_eq_of_notMem_Icc hxy.le (hdcc _ ((birthday_restrict_le j c).trans_lt hj))
      · rw [hcxy _ le_rfl x (Set.left_mem_Icc.2 hxy.le),
          hcxy _ le_rfl y (Set.right_mem_Icc.2 hxy.le)]
        apply sign_sub_lt_of_mem_Icc hxy
        simpa

theorem toSignExpansion_apply (x : Surreal.{u}) (o : NatOrdinal.{u})
    : toSignExpansion x o = .sign (x - x.restrict o) :=
  (rfl)

theorem toSignExpansion_eq_neg_one_iff {x : Surreal.{u}} {o : NatOrdinal.{u}}
    : toSignExpansion x o = -1 ↔ x < x.restrict o := by
  rw [toSignExpansion_apply, sign_eq_neg_one_iff, sub_lt_zero]

theorem toSignExpansion_eq_zero_iff {x : Surreal.{u}} {o : NatOrdinal.{u}}
    : toSignExpansion x o = 0 ↔ x.restrict o = x := by
  rw [toSignExpansion_apply, sign_eq_zero_iff, sub_eq_zero, eq_comm]

theorem toSignExpansion_eq_one_iff {x : Surreal.{u}} {o : NatOrdinal.{u}}
    : toSignExpansion x o = 1 ↔ x.restrict o < x := by
  rw [toSignExpansion_apply, sign_eq_one_iff, sub_pos]

@[simp]
theorem length_toSignExpansion (x : Surreal.{u}) : (toSignExpansion x).length = x.birthday := by
  apply eq_of_forall_ge_iff
  intro c
  cases c with
  | top => simp
  | coe c => rw [← apply_eq_zero, toSignExpansion_eq_zero_iff, restrict_eq_self, WithTop.coe_le_coe]

@[simp]
theorem toSignExpansion_restrict {x : Surreal.{u}} {o : NatOrdinal.{u}}
    : toSignExpansion (x.restrict o) = (toSignExpansion x).restrict o := by
  ext o'
  obtain h | h := lt_or_ge o' o
  · rw [toSignExpansion_apply, restrict_restrict, min_eq_right_of_lt h,
      restrict_apply_of_coe_lt (WithTop.coe_lt_coe.2 h), toSignExpansion_apply]
    simp_rw [sign_apply, sub_pos, sub_neg,
      lt_restrict_iff_lt ((birthday_restrict_le o' x).trans_lt h),
      restrict_lt_iff_lt ((birthday_restrict_le o' x).trans_lt h)]
  · rw [restrict_apply_of_le_coe (WithTop.coe_le_coe.2 h), apply_eq_zero, length_toSignExpansion,
      WithTop.coe_le_coe]
    exact (birthday_restrict_le o x).trans h

@[simp]
theorem small_toSignExpansion (x : Surreal) : (toSignExpansion x).Small :=
  small_iff_length_lt_top.2 (by simp)

theorem range_toSignExpansion : Set.range toSignExpansion.{u} = .ofPred SignExpansion.Small := by
  apply subset_antisymm
  · simp [Set.range_subset_iff]
  · intro f hf
    rw [Set.mem_ofPred, small_iff_length_ne_top, WithTop.ne_top_iff_exists] at hf
    obtain ⟨l, hl⟩ := hf
    rw [Set.mem_range]
    induction l using WellFoundedLT.induction generalizing f with
    | ind l ih
    replace ih (f : SignExpansion) (hl : f.length < l) :=
      ih (f.length.untop (ne_top_of_lt hl)) ((WithTop.untop_lt_iff _).2 hl) (WithTop.coe_untop _ _)
    choose u hu using ih
    let g : IGame :=
      !{fun p => {s : IGame.{u} | s.birthday < l} ∩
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
    induction o using WellFoundedLT.induction with
    | ind o ih
    obtain ⟨k, nk, hkg, hkb⟩ := birthday_eq_iGameBirthday ((Surreal.mk g).restrict o)
    cases hfo : f o with
    | zero =>
      rw [toSignExpansion_eq_zero_iff, restrict_eq_self]
      apply ((birthday_mk_le g).trans hgo).trans
      rw [← WithTop.coe_le_coe, hl, ← apply_eq_zero, hfo]
    | neg_one =>
      rw [toSignExpansion_eq_neg_one_iff, ← hkg, mk_lt_mk]
      apply Numeric.lt_right
      rw [moves_ofSets, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_ofPred]
      refine ⟨(hkb.trans_le (birthday_restrict_le o (Surreal.mk g))).trans_lt ?_, nk, ?_⟩
      · rw [← WithTop.coe_lt_coe, hl, ← not_le, ← apply_eq_zero, hfo]
        decide
      · rw [hkg]
        refine ⟨o, fun j hj => ?_, ?_⟩
        · simp [← ih j hj, restrict_apply_of_coe_lt (WithTop.coe_lt_coe.2 hj)]
        · simp [hfo, restrict_apply_of_le_coe le_rfl]
    | one =>
      rw [toSignExpansion_eq_one_iff, ← hkg, mk_lt_mk]
      apply Numeric.left_lt
      rw [moves_ofSets, Set.mem_inter_iff, Set.mem_ofPred, Set.mem_ofPred]
      refine ⟨(hkb.trans_le (birthday_restrict_le o (Surreal.mk g))).trans_lt ?_, nk, ?_⟩
      · rw [← WithTop.coe_lt_coe, hl, ← not_le, ← apply_eq_zero, hfo]
        decide
      · rw [hkg]
        refine ⟨o, fun j hj => ?_, ?_⟩
        · simp [← ih j hj, restrict_apply_of_coe_lt (WithTop.coe_lt_coe.2 hj)]
        · simp [hfo, restrict_apply_of_le_coe le_rfl]

end Surreal

/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Surreal.Birthday.Basic
public import CombinatorialGames.Surreal.HahnSeries.TermSeq

/-!
# Converting between surreal Hahn series and surreals

This map defines the two-way conversion between {name}`Surreal.HahnSeries` and {name}`Surreal`, and
proves it an order isomorphism (`Surreal.toHahnSeriesOrderIso`). Both sides of this conversion are
quite technical constructions which require auxiliary definitions.

## Hahn series to surreals

For a given surreal Hahn series `x` and a player `p`, we define sets `truncRel p x` of surreal Hahn
series by truncating `x` at some element `e` of its support, and adding `single r e` for
`p.LT r (x.coeff e)`. These are always small sets.

We first define a map `HahnSeries → IGame` via limit recursion on the length of the Hahn series. For
a Hahn series of successor length, we define `toIGame (x + single r e) = toIGame x + r * ω^ e`.
For a Hahn series of limit (or zero) length, we define
`toIGame x = !{fun p ↦ toIGame '' (truncRel p x)}`. This definition is well-founded, as all elements
in `truncRel p x` have a smaller length than `x`, whenever `x` has a limit length.

We use mutual induction to show that `toIGame x` is always numeric, and that `toIGame` is strictly
monotone. As a corollary, the equivalence `toIGame x ≈ !{fun p ↦ toIGame '' (truncRel p x)}` holds
unconditionally.

## Surreals to Hahn series

For a given surreal `x`, we define the type `PartialSum x` of partial sums of `x`. These are surreal
Hahn series `y` characterized by the equation `y.term i = (x - y).leadingTerm` for every
`i < y.length`. The idea is that terms of `PartialSum x` represent successive approximations to the
Hahn series which correspond to `x`, which will be the longest one.

We define a `Preorder` instance on `PartialSum x` via the lift of the `length` function. We first
show that `length` is injective on `PartialSum x`, meaning we can lift this to a linear order. We
then show that `PartialSum x` is `Small` via a birthday argument. We build a `CompleteLinearOrder`
instance, by setting the supremum to the directed union of series. Finally, we show that
`⊤ : PartialSum x` must be a Hahn series with `toSurreal ⊤ = x`; if it wasn't, we'd be able to
extend it by at least one entry.
-/

universe u

open IGame Order Set

public noncomputable section

/-! ## Hahn series as games -/

namespace Surreal.HahnSeries

/--
We have `y ∈ truncSet p x` whenever `x = y.trunc i + single i r` for some `i ∈ y.support` and
`p.LT r (y.coeff i)`.

This set will be used to define the moves of `HahnSeries.toIGame`.
-/
def truncSet (p : Player) (x : HahnSeries) : Set HahnSeries :=
  range fun i : (j : x.support) × {r // p.LT r (x.coeff j)} ↦ x.trunc i.1 + single i.1 i.2

instance small_truncSet (p : Player) (x : HahnSeries.{u}) : Small.{u} (truncSet p x) := by
  unfold truncSet; infer_instance

@[aesop simp]
theorem mem_truncSet_iff {p : Player} {x y : HahnSeries}
    : x ∈ truncSet p y
      ↔ ∃ i ∈ y.support, ∃ r : ℝ, p.LT r (y.coeff i) ∧ y.trunc i + single i r = x := by
  simp [truncSet]

@[simp]
theorem forall_mem_truncSet {p : Player} {y : HahnSeries} {P : HahnSeries → Prop}
    : (∀ x ∈ truncSet p y, P x)
      ↔ ∀ i ∈ y.support, ∀ r : ℝ, p.LT r (y.coeff i) → P (y.trunc i + single i r) := by
  aesop

@[simp]
theorem exists_mem_truncSet {p : Player} {y : HahnSeries} {P : HahnSeries → Prop}
    : (∃ x ∈ truncSet p y, P x)
      ↔ ∃ i ∈ y.support, ∃ r : ℝ, p.LT r (y.coeff i) ∧ P (y.trunc i + single i r) := by
  aesop

@[simp]
theorem truncSet_zero (p : Player) : truncSet p 0 = ∅ := by aesop

theorem trunc_add_single_mem_truncSet
    {p : Player} {x : HahnSeries} {i : Surreal} {r : ℝ}
    (hi : i ∈ x.support) (hr : p.LT r (x.coeff i))
    : x.trunc i + single i r ∈ truncSet p x := by
  aesop

theorem lt_of_mem_truncSet {p : Player} {x y : HahnSeries} (h : x ∈ truncSet p y) : p.LT x y := by
  obtain ⟨⟨⟨i, hi⟩, s, hs⟩, rfl⟩ := h
  simp_rw [Player.LT, HahnSeries.lt_def]
  cases p <;> (
    use i
    aesop
  )

theorem length_le_of_mem_truncSet {p : Player} {x y : HahnSeries} (h : x ∈ truncSet p y)
    : x.length ≤ y.length := by
  obtain ⟨⟨i, hi⟩, rfl⟩ := h
  apply (length_add_single_le ..).trans
  · rw [add_one_le_iff]
    exact length_trunc_lt i.prop
  · simp

theorem length_lt_of_mem_truncSet
    {p : Player} {x y : HahnSeries} (hy : IsSuccPrelimit y.length) (h : x ∈ truncSet p y)
    : x.length < y.length := by
  obtain ⟨⟨i, hi⟩, rfl⟩ := h
  apply (length_add_single_le ..).trans_lt
  · exact hy.add_one_lt <| length_trunc_lt i.prop
  · simp

private theorem exists_ne_zero_playerLT (p : Player) (r : ℝ) : ∃ s ≠ 0, p.LT s r := by
  cases p with
  | left => use min (r - 1) (-1); grind
  | right => use max (r + 1) 1; grind

theorem truncSet_truncIdx_ssubset {p : Player} {x : HahnSeries} {i : Ordinal} (h : i < x.length)
    : truncSet p (truncIdx x i) ⊂ truncSet p x := by
  constructor
  · intro y hy
    rw [mem_truncSet_iff] at hy ⊢
    obtain ⟨a, ha, r, hr, rfl⟩ := hy
    refine ⟨a, support_truncIdx_subset _ _ ha, r, ?_, ?_⟩
    · rwa [coeff_truncIdx_of_mem le_rfl ha] at hr
    · rw [trunc_truncIdx_of_mem le_rfl ha]
  · rw [not_subset, exists_mem_truncSet]
    obtain ⟨s, hs, hs'⟩ := exists_ne_zero_playerLT p (x.coeff (x.exp ⟨i, h⟩))
    refine
      ⟨x.exp ⟨i, h⟩, Subtype.coe_prop _, s, hs', fun H ↦ (length_le_of_mem_truncSet H).not_gt ?_⟩
    rw [trunc_exp, length_truncIdx_add_single _ hs, length_truncIdx, Order.lt_add_one_iff]
    exact min_le_left ..

theorem truncSet_truncIdx_subset {p : Player} {x : HahnSeries} {i : Ordinal}
    : truncSet p (truncIdx x i) ⊆ truncSet p x := by
  obtain hi | hi := lt_or_ge i x.length
  · exact (truncSet_truncIdx_ssubset hi).le
  · rw [truncIdx_of_ge hi]

theorem truncSet_truncIdx_strictMonoOn {p : Player} {x : HahnSeries}
    : StrictMonoOn (fun i ↦ truncSet p (truncIdx x i)) (Iio x.length) := by
  intro i hi j hj h
  dsimp
  rw [← min_eq_right h.le, ← truncIdx_truncIdx]
  apply truncSet_truncIdx_ssubset _
  simpa using ⟨h, hi⟩

theorem truncSet_truncIdx_monotone {p : Player} {x : HahnSeries}
    : Monotone fun i ↦ truncSet p (truncIdx x i) := by
  intro i j h
  dsimp
  rw [← min_eq_right h, ← truncIdx_truncIdx]
  exact truncSet_truncIdx_subset

/--
The game that corresponds to a given surreal Hahn series. This is an arbitrary representative for
`HahnSeries.toSurreal`, which we use in its place while we prove that this game is numeric.
-/
@[coe]
def toIGame (x : HahnSeries) : IGame :=
  lengthRecOn x
    (fun _ i r _ _ IH ↦ IH + r * ω^ i.out)
    fun y hy IH ↦
      !{fun p ↦ range fun i : truncSet p y ↦ IH i <| length_lt_of_mem_truncSet hy i.prop}

theorem toIGame_succ
    {x : HahnSeries} {i : Surreal} {r : ℝ} (hi : ∀ j ∈ x.support, i < j) (hr : r ≠ 0)
    : toIGame (x + single i r) = toIGame x + r * ω^ i.out :=
  lengthRecOn_succ hi hr

theorem toIGame_succ_equiv {x : HahnSeries} {i : Surreal} {r : ℝ} (hi : ∀ j ∈ x.support, i < j)
    : toIGame (x + single i r) ≈ toIGame x + r * ω^ i.out := by
  obtain rfl | hr := eq_or_ne r 0
  · rw [single_zero, add_zero, antisymmRel_comm, add_equiv_left_iff, ← Surreal.mk_eq_mk]
    simp
  · rw [toIGame_succ hi hr]

theorem toIGame_limit {x : HahnSeries} (hx : IsSuccPrelimit x.length)
    : toIGame x = !{fun p ↦ toIGame '' truncSet p x} := by
  simp_rw [image_eq_range]
  exact lengthRecOn_limit hx

theorem moves_toIGame_limit {p : Player} {x : HahnSeries} (hx : IsSuccPrelimit x.length)
    : (toIGame x).moves p = toIGame '' truncSet p x := by
  rw [toIGame_limit hx, moves_ofSets]

@[simp]
theorem toIGame_zero : toIGame 0 = 0 := by ext; simp [toIGame_limit]

private theorem playerLT_toIGame_of_mem_truncSet_of_IH
    (p : Player)
    {x y : HahnSeries} (hx : x ∈ truncSet p y) [hy : Numeric (toIGame y)]
    (IH : ∀ z, length z < y.length → Numeric (toIGame z))
    : p.LT (toIGame x) (toIGame y) := by
  induction y using lengthRecOn generalizing hy x with
  | succ y i r hi hr IH' =>
    obtain ⟨⟨⟨j, hj⟩, s, hs⟩, rfl⟩ := hx
    rw [coeff_add_apply] at hs
    replace hj := union_subset_union_right y.support support_single_subset (support_add_subset hj)
    have hij : i ≤ j := by rw [le_iff_lt_or_eq]; aesop
    dsimp
    rw [trunc_add, trunc_single_of_ge hij, add_zero, toIGame_succ hi hr,
      Player.lt_congr_left (toIGame_succ_equiv (by simp))]
    obtain hj | rfl := hj
    · replace hij := hi _ hj
      rw [coeff_single_of_ne hij.ne, add_zero] at hs
      have hst (t : ℝ) : s * ω^ j.out ≈ t * ω^ j.out + ↑(s - t) * ω^ j.out := by
        simp [← Surreal.mk_eq_mk, sub_mul]
      cases p with
      | left =>
        dsimp [Player.LT]
        obtain ⟨t, ht, ht'⟩ := exists_between hs
        grw [hst t, ← add_assoc]
        apply add_lt_add _ (Numeric.mul_wpow_lt_mul_wpow_of_neg ..)
        · grw [← toIGame_succ_equiv (by simp)]
          simp_rw [length_add_single hi hr, lt_add_one_iff] at IH
          have := IH _ le_rfl
          apply IH'
          · rw [mem_truncSet_iff]
            exact ⟨j, hj, t, ht', rfl⟩
          · exact fun z hz ↦ IH z hz.le
        · rwa [sub_neg]
        · simpa [← Surreal.mk_lt_mk]
      | right =>
        dsimp [Player.LT]
        obtain ⟨t, ht, ht'⟩ := exists_between hs
        grw [hst t, ← add_assoc]
        apply add_lt_add _ (Numeric.mul_wpow_lt_mul_wpow_of_pos ..)
        · grw [← toIGame_succ_equiv (by simp)]
          simp_rw [length_add_single hi hr, lt_add_one_iff] at IH
          have := IH _ le_rfl
          apply IH'
          · rw [mem_truncSet_iff]
            exact ⟨j, hj, t, ht, rfl⟩
          · exact fun z hz ↦ IH z hz.le
        · rwa [sub_pos]
        · simpa [← Surreal.mk_lt_mk]
    · rw [trunc_eq_self hi]
      have : y.coeff j = 0 := by
        by_contra h
        exact (hi _ h).false
      cases p <;> simpa [this] using hs
  | limit y hy' =>
    apply Numeric.playerLT
    rw [moves_toIGame_limit hy']
    exact mem_image_of_mem _ hx

private theorem numeric_toIGame_of_IH
    (x : HahnSeries)
    (IH : ∀ {y z},
      length y < x.length → length z < x.length
        → Numeric (toIGame y) ∧ Numeric (toIGame z) ∧ (y < z → toIGame y < toIGame z))
    : Numeric (toIGame x) := by
  have IH' {y : HahnSeries} (hy : y.length < _) := (IH hy hy).1
  cases x using lengthRecOn with
  | succ x i r hi hr =>
    rw [toIGame_succ hi hr]
    have hx : x.length < (x + single i r).length := by rw [length_add_single hi hr, lt_add_one_iff]
    have := IH' hx
    infer_instance
  | limit _ hx =>
    rw [toIGame_limit hx]
    apply Numeric.mk
    · simp only [moves_ofSets, forall_mem_image]
      exact fun y hy z hz ↦
        (IH (length_lt_of_mem_truncSet hx hy) (length_lt_of_mem_truncSet hx hz)).2.2 <|
          (lt_of_mem_truncSet hy).trans (lt_of_mem_truncSet hz)
    · simpa [-Player.forall] using fun p i r hi hr ↦
        IH' <| length_lt_of_mem_truncSet hx (trunc_add_single_mem_truncSet hi hr)

private theorem numeric_toIGame_aux
    {o : Ordinal} {x y : HahnSeries} (_ : x.length < o) (_ : y.length < o)
    : Numeric (toIGame x) ∧ Numeric (toIGame y) ∧ (x < y → toIGame x < toIGame y) := by
  have hx' := numeric_toIGame_of_IH x numeric_toIGame_aux
  have hy' := numeric_toIGame_of_IH y numeric_toIGame_aux
  have IHx (z) (hz : length z < x.length) : Numeric (toIGame z) := (numeric_toIGame_aux hz hz).1
  have IHy (z) (hz : length z < y.length) : Numeric (toIGame z) := (numeric_toIGame_aux hz hz).1
  refine ⟨hx', hy', fun h ↦ ?_⟩
  obtain ⟨i, hi, hi'⟩ := lt_def.1 h
  dsimp at *
  obtain hx | hx := eq_or_ne (x.coeff i) 0 <;> obtain hy | hy := eq_or_ne (y.coeff i) 0
  · simp_all
  · by_cases! H : ∀ j : x.support, i < j
    · apply playerLT_toIGame_of_mem_truncSet_of_IH left _ IHy
      rw [mem_truncSet_iff]
      use i, hy, x.coeff i, hi'
      ext j
      have (hj : j < i) : x.coeff j = 0 := by
        by_contra hj'
        exact (H ⟨_, hj'⟩).not_gt hj
      have := lt_trichotomy i j
      aesop
    · obtain ⟨⟨j, hj⟩, (hj' : j ≤ i), hij⟩ := wellFounded_gt.has_min {j : x.support | j ≤ i} H
      obtain rfl | hj' := hj'.eq_or_lt
      · cases hj hx
      · obtain ⟨r, hr⟩ := exists_gt (x.coeff j)
        trans toIGame (x.trunc j + single j r)
        · apply playerLT_toIGame_of_mem_truncSet_of_IH right _ IHx
          rw [mem_truncSet_iff]
          use j, hj, r
        · rw [hx] at hi'
          obtain ⟨s, hs, hs'⟩ := exists_between hi'
          trans toIGame (y.trunc i + single i s)
          · grw [toIGame_succ_equiv (by simp), toIGame_succ (by simp) hs.ne']
            apply add_lt_add_of_le_of_lt (le_of_eq _)
            · apply Numeric.mul_wpow_lt_mul_wpow_of_pos _ hs
              simpa [← Surreal.mk_lt_mk]
            · congr 1
              trans x.trunc i
              · refine trunc_eq_trunc hj'.le fun k hj hi ↦ ?_
                by_contra h
                exact hij ⟨_, h⟩ hi hj
              · aesop
          · apply playerLT_toIGame_of_mem_truncSet_of_IH left _ IHy
            rw [mem_truncSet_iff]
            use i, hy, s
  -- TODO: can we more immediately prove this case from the previous?
  · by_cases! H : ∀ j : y.support, i < j
    · apply playerLT_toIGame_of_mem_truncSet_of_IH right _ IHx
      rw [mem_truncSet_iff]
      use i, hx, y.coeff i, hi'
      ext j
      have (hj : j < i) : y.coeff j = 0 := by
        by_contra hj'
        exact (H ⟨_, hj'⟩).not_gt hj
      have := lt_trichotomy i j
      aesop (add safe tactic (by order))
    · obtain ⟨⟨j, hj⟩, (hj' : j ≤ i), hij⟩ := wellFounded_gt.has_min {j : y.support | j ≤ i} H
      obtain rfl | hj' := hj'.eq_or_lt
      · cases hj hy
      · obtain ⟨r, hr⟩ := exists_lt (y.coeff j)
        trans toIGame (y.trunc j + single j r)
        · rw [hy] at hi'
          obtain ⟨s, hs', hs⟩ := exists_between hi'
          trans toIGame (x.trunc i + single i s)
          · apply playerLT_toIGame_of_mem_truncSet_of_IH right _ IHx
            rw [mem_truncSet_iff]
            use i, hx, s
          · grw [toIGame_succ (by simp) hs.ne, toIGame_succ_equiv (by simp)]
            apply add_lt_add_of_le_of_lt (le_of_eq _)
            · apply Numeric.mul_wpow_lt_mul_wpow_of_neg _ hs
              simpa [← Surreal.mk_lt_mk]
            · congr 1
              trans y.trunc i
              · aesop
              · symm
                refine trunc_eq_trunc hj'.le fun k hj hi ↦ ?_
                by_contra h
                exact hij ⟨_, h⟩ hi hj
        · apply playerLT_toIGame_of_mem_truncSet_of_IH left _ IHy
          rw [mem_truncSet_iff]
          use j, hj, r
  · obtain ⟨r, hr, hr'⟩ := exists_between hi'
    trans toIGame (x.trunc i + single i r)
    · apply playerLT_toIGame_of_mem_truncSet_of_IH right _ IHx
      rw [mem_truncSet_iff]
      use i, hx, r
    · apply playerLT_toIGame_of_mem_truncSet_of_IH left _ IHy
      rw [mem_truncSet_iff]
      use i, hy, r, hr'
      aesop
termination_by o

instance numeric_toIGame (x : HahnSeries) : Numeric (toIGame x) :=
  (numeric_toIGame_aux (lt_add_one _) (lt_add_one _)).1

theorem toIGame_strictMono : StrictMono toIGame := by
  refine fun x y h ↦ (numeric_toIGame_aux (o := max (x.length + 1) (y.length + 1)) ?_ ?_).2.2 h
    <;> simp

@[simp, norm_cast]
theorem toIGame_lt_toIGame_iff {x y : HahnSeries} : toIGame x < toIGame y ↔ x < y :=
  toIGame_strictMono.lt_iff_lt

@[simp, norm_cast]
theorem toIGame_le_toIGame_iff {x y : HahnSeries} : toIGame x ≤ toIGame y ↔ x ≤ y :=
  toIGame_strictMono.le_iff_le

@[simp, norm_cast]
theorem toIGame_equiv_toIGame_iff {x y : HahnSeries} : toIGame x ≈ toIGame y ↔ x = y := by
  simp [AntisymmRel, le_antisymm_iff]

@[simp, norm_cast]
theorem toIGame_inj {x y : HahnSeries} : toIGame x = toIGame y ↔ x = y :=
  toIGame_strictMono.injective.eq_iff

theorem toIGame_equiv (x : HahnSeries) : toIGame x ≈ !{fun p ↦ toIGame '' truncSet p x} := by
  induction x using lengthRecOn with
  | succ x i r hi hr IH =>
    have hi' : i ∉ x.support := fun hi' ↦ (hi i hi').false
    apply Fits.equiv_of_forall_mem_moves_of_equiv
      (!{fun p ↦ toIGame '' truncSet p x}
        + !{(fun s : ℝ ↦ s * ω^ i.out) '' Iio r | (fun s : ℝ ↦ s * ω^ i.out) '' Ioi r})
    · grw [toIGame_succ hi hr, Numeric.realCast_mul_wpow_equiv, IH]
    · constructor
      all_goals
        rw [moves_ofSets, forall_mem_image]
        intro y hy
        simpa using lt_of_mem_truncSet hy
    · simp_rw [forall_mem_moves_add, moves_ofSets, Player.cases,
        forall_mem_image, exists_mem_image, forall_mem_truncSet, exists_mem_truncSet, trunc_add]
      constructor
      · intro j hj s hs
        obtain ⟨t, ht⟩ := exists_lt ((x + single i r).coeff i)
        refine ⟨i, ?_, t, ht, ?_⟩
        · simp_all
        · grw [← Numeric.realCast_mul_wpow_equiv, trunc_single_of_ge le_rfl,
            ← toIGame_succ_equiv (by aesop), toIGame_le_toIGame_iff]
          refine (lt_def.2 ⟨j, fun k hk ↦ ?_, ?_⟩).le
          · simp only [coeff_add_apply, Pi.toColex_apply, add_zero]
            rw [coeff_trunc_of_lt hk, coeff_trunc_of_lt ((hi _ hj).trans hk)]
            grind
          · aesop
      · intro s hs
        obtain ⟨t, ht, ht'⟩ := exists_between (α := ℝ) hs
        refine ⟨i, ?_, t, ?_, ?_⟩
        · simp_all
        · simp_all
        · grw [trunc_single_of_ge le_rfl, ← IH, toIGame_succ_equiv (by simp), trunc_eq_self hi]
          simpa using ht.le
    -- TODO: can we more immediately prove this case from the previous?
    · simp_rw [forall_mem_moves_add, moves_ofSets, Player.cases,
        forall_mem_image, exists_mem_image, forall_mem_truncSet, exists_mem_truncSet, trunc_add]
      constructor
      · intro j hj s hs
        obtain ⟨t, ht⟩ := exists_gt ((x + single i r).coeff i)
        refine ⟨i, ?_, t, ht, ?_⟩
        · simp_all
        · grw [← Numeric.realCast_mul_wpow_equiv, trunc_single_of_ge le_rfl,
            ← toIGame_succ_equiv (by aesop), toIGame_le_toIGame_iff]
          refine (lt_def.2 ⟨j, fun k hk ↦ ?_, ?_⟩).le
          · simp only [coeff_add, Pi.toColex_apply, Pi.add_apply, add_zero]
            rw [coeff_trunc_of_lt hk, coeff_trunc_of_lt ((hi _ hj).trans hk)]
            grind
          · aesop
      · intro s hs
        obtain ⟨t, ht, ht'⟩ := exists_between (α := ℝ) hs
        refine ⟨i, ?_, t, ?_, ?_⟩
        · simp_all
        · simp_all
        · grw [trunc_single_of_ge le_rfl, ← IH, toIGame_succ_equiv (by simp), trunc_eq_self hi]
          simpa using ht'.le
  | limit x hx IH => rw [toIGame_limit hx]

instance numeric_ofSets_truncSet (x : HahnSeries) : Numeric !{fun p ↦ toIGame '' truncSet p x} := by
  rw [numeric_def]
  constructor
  · simp_rw [moves_ofSets, forall_mem_image]
    intro i hi j hj
    exact_mod_cast (lt_of_mem_truncSet hi).trans (lt_of_mem_truncSet hj)
  · simp [numeric_toIGame]

theorem fits_ofSets_truncSet (x : HahnSeries) (i : Ordinal)
    : (toIGame x).Fits !{fun p ↦ toIGame '' truncSet p (x.truncIdx i)} := by
  constructor
  all_goals
    intro k hk
    rw [moves_ofSets] at hk
    obtain ⟨k, hk, rfl⟩ := hk
    rw [toIGame_le_toIGame_iff, not_le]
    exact lt_of_mem_truncSet (truncSet_truncIdx_subset hk)

/-- The surreal that corresponds to a given surreal Hahn series. -/
@[coe, expose]
def toSurreal (x : HahnSeries) : Surreal := .mk (toIGame x)

@[simp]
theorem mk_toIGame (x : HahnSeries) : Surreal.mk x.toIGame = toSurreal x := rfl

instance : Coe HahnSeries Surreal where
  coe := toSurreal

theorem toSurreal_strictMono : StrictMono toSurreal := toIGame_strictMono

@[simp, norm_cast]
theorem toSurreal_lt_toSurreal_iff {x y : HahnSeries} : toSurreal x < toSurreal y ↔ x < y :=
  toIGame_lt_toIGame_iff

@[simp, norm_cast]
theorem toSurreal_le_toSurreal_iff {x y : HahnSeries} : toSurreal x ≤ toSurreal y ↔ x ≤ y :=
  toIGame_le_toIGame_iff

@[simp, norm_cast]
theorem toSurreal_inj {x y : HahnSeries} : toSurreal x = toSurreal y ↔ x = y :=
  toSurreal_strictMono.injective.eq_iff

@[simp]
theorem toSurreal_zero : toSurreal 0 = 0 := by simp [toSurreal]

/-- This is just a special case of `toSurreal_add`. -/
theorem toSurreal_succ {x : HahnSeries} {i : Surreal} {r : ℝ} (hi : ∀ j ∈ x.support, i < j)
    : toSurreal (x + single i r) = toSurreal x + r * ω^ i := by
  simpa using Surreal.mk_eq (toIGame_succ_equiv hi)

@[simp]
theorem toSurreal_single (i : Surreal) (r : ℝ) : toSurreal (single i r) = r * ω^ i := by
  rw [← zero_add (single i r), toSurreal_succ] <;> simp

theorem toSurreal_single_one (i : Surreal) : toSurreal (single i 1) = ω^ i := by simp

@[simp]
theorem toSurreal_one : toSurreal 1 = 1 := by simpa using toSurreal_single 0 1

theorem toSurreal_of_length_le_add_one {x : HahnSeries} {i : Ordinal} (hi : x.length ≤ i + 1)
    : toSurreal x = toSurreal (x.truncIdx i) + x.term i := by
  obtain hi | hi := hi.eq_or_lt
  · conv_lhs => rw [eq_of_length_eq_add_one hi]
    rw [toSurreal_succ]
    · rw [term_of_lt]
    · aesop
  · rw [Order.lt_add_one_iff] at hi
    rw [truncIdx_of_ge hi, term_of_ge hi, add_zero]

theorem toSurreal_def' (x : HahnSeries) : toSurreal x = .mk !{fun p ↦ toIGame '' (truncSet p x)} :=
  Surreal.mk_eq <| toIGame_equiv x

theorem toSurreal_def (x : HahnSeries)
    : toSurreal x
      = !{fun p ↦ toSurreal '' (truncSet p x)}'(by
          rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
          exact_mod_cast (lt_of_mem_truncSet hi).trans (lt_of_mem_truncSet hj)
        ) := by
  rw [toSurreal_def', Surreal.mk_ofSets']
  congr
  aesop

theorem leadingTerm_sub_truncIdx (x : HahnSeries) (i : Ordinal)
    : Surreal.leadingTerm (x - x.truncIdx i) = x.term i := by
  obtain hi | hi := le_or_gt x.length i
  · rw [term_of_ge hi, truncIdx_of_ge hi, sub_self, Surreal.leadingTerm_zero]
  · rw [term_of_lt hi]
    apply Surreal.leadingTerm_eq (by simpa) <;> refine fun s hs ↦ le_of_lt ?_
    on_goal 1 => rw [lt_sub_iff_add_lt']
    on_goal 2 => rw [sub_lt_iff_lt_add']
    all_goals
      rw [← toSurreal_succ (by aesop), toSurreal_lt_toSurreal_iff, lt_def, truncIdx_of_lt hi]
      use x.exp ⟨i, hi⟩
      simp only [trunc_exp, coeff_add_apply, Pi.toColex_apply, coeff_single_self, coeff_exp]
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rw [coeff_truncIdx_of_lt hi hj, coeff_single_of_ne hj.ne, add_zero]
      · rwa [coeff_truncIdx_of_ge hi le_rfl, zero_add]

theorem leadingCoeff_sub_truncIdx (x : HahnSeries) (i : Ordinal)
    : Surreal.leadingCoeff (x - x.truncIdx i) = x.coeffIdx i := by
  rw [← Surreal.leadingCoeff_leadingTerm, leadingTerm_sub_truncIdx, leadingCoeff_term]

/-- This proves the characterization of {name}`leadingTerm`. -/
theorem leadingTerm_toSurreal (x : HahnSeries) : x.toSurreal.leadingTerm = x.term 0 := by
  simpa using leadingTerm_sub_truncIdx x 0

/-- This proves the characterization of {name}`leadingCoeff`. -/
theorem leadingCoeff_toSurreal (x : HahnSeries) : x.toSurreal.leadingCoeff = x.coeffIdx 0 := by
  simpa using leadingCoeff_sub_truncIdx x 0

theorem birthday_truncIdx_le (x : HahnSeries) (i : Ordinal)
    : Surreal.birthday (x.truncIdx i) ≤ Surreal.birthday x := by
  conv_lhs => rw [toSurreal_def']
  exact (fits_ofSets_truncSet ..).surrealBirthday_le

theorem birthday_truncIdx_lt {x : HahnSeries} {i : Ordinal} (h : i < x.length)
    : Surreal.birthday (x.truncIdx i) < Surreal.birthday x := by
  conv_lhs => rw [toSurreal_def']
  apply (fits_ofSets_truncSet ..).surrealBirthday_lt
  grw [← toIGame_equiv, toIGame_equiv_toIGame_iff]
  exact (truncIdx_ne h).symm

theorem birthday_truncIdx_monotone (x : HahnSeries)
    : Monotone fun i ↦ Surreal.birthday (truncIdx x i) := by
  intro i j h
  convert birthday_truncIdx_le (x.truncIdx j) i using 3
  rw [truncIdx_truncIdx, min_eq_right h]

theorem birthday_truncIdx_strictMonoOn (x : HahnSeries)
    : StrictMonoOn (fun i ↦ Surreal.birthday (truncIdx x i)) (Iio x.length) := by
  intro i hi j hj h
  convert birthday_truncIdx_lt (x := x.truncIdx j) (i := i) _ using 3
  · rw [truncIdx_truncIdx, min_eq_right h.le]
  · simp_all

theorem birthday_trunc_le (x : HahnSeries) (i : Surreal)
    : Surreal.birthday (x.trunc i) ≤ Surreal.birthday x := by
  obtain ⟨j, hj⟩ := trunc_mem_range_truncIdx x i
  rw [← hj]
  exact birthday_truncIdx_le ..

theorem birthday_trunc_antitone (x : HahnSeries)
    : Antitone fun i ↦ Surreal.birthday (trunc x i) := by
  intro i j h
  dsimp
  convert birthday_trunc_le (x.trunc i) j using 2
  rw [trunc_trunc, max_eq_right h]

end HahnSeries

/-! ## Surreals as Hahn series -/

/--
An auxiliary type containing the truncations of `x.toHahnSeries`.

We show that this type, ordered by length, forms a complete linear order. In particular, it has a
supremum, which will satisfy `toSurreal ⊤ = x`.
-/
@[ext]
structure PartialSum (x : Surreal) : Type _ where
  /-- The underlying `HahnSeries`. -/
  carrier : HahnSeries
  /-- Every term matches that of `x.toHahnSeries`. -/
  term_eq_leadingTerm_sub {i} (hi : i < carrier.length)
    : carrier.term i = (x - carrier.truncIdx i).leadingTerm

namespace PartialSum
variable {x : Surreal.{u}}

open HahnSeries

instance : Bot (PartialSum x) where
  bot := ⟨0, by simp⟩

theorem carrier_injective : Function.Injective (carrier (x := x)) := by
  intro i j h
  ext
  rw [h]

@[simp]
theorem carrier_inj {y z : PartialSum x} : y.carrier = z.carrier ↔ y = z := carrier_injective.eq_iff

@[simp]
theorem carrier_bot : carrier (⊥ : PartialSum x) = 0 := rfl

/-- The length of the carrier. -/
abbrev length (y : PartialSum x) : Ordinal := y.carrier.length

theorem length_bot : length (⊥ : PartialSum x) = 0 := by simp

instance : Preorder (PartialSum x) := .lift length

instance : WellFoundedLT (PartialSum x) := InvImage.wf length wellFounded_lt

instance : WellFoundedRelation (PartialSum x) := ⟨_, wellFounded_lt⟩

theorem length_strictMono : StrictMono (length (x := x)) := fun _ _ ↦ id

@[simp]
theorem length_lt_length {y z : PartialSum x} : length y < length z ↔ y < z := .rfl
@[simp]
theorem length_le_length {y z : PartialSum x} : length y ≤ length z ↔ y ≤ z := .rfl

/-- Truncating the series preserves that it is a partial sum. -/
def truncIdx (y : PartialSum x) (i : Ordinal) : PartialSum x where
  carrier := y.carrier.truncIdx i
  term_eq_leadingTerm_sub {j} hj := by
    have hj' : j < i := hj.trans_le (by simp)
    rw [term_truncIdx_of_lt hj', truncIdx_truncIdx, min_eq_right hj'.le]
    apply y.term_eq_leadingTerm_sub (hj.trans_le _)
    simp

@[simp]
theorem carrier_truncIdx (y : PartialSum x) (i : Ordinal)
    : (y.truncIdx i).carrier = y.carrier.truncIdx i :=
  (rfl)

@[simp, grind =]
theorem length_truncIdx (y : PartialSum x) (i : Ordinal) : (y.truncIdx i).length = min i y.length :=
  y.carrier.length_truncIdx i

theorem truncIdx_le (y : PartialSum x) (i : Ordinal) : y.truncIdx i ≤ y :=
  (length_truncIdx ..).trans_le (min_le_right ..)

@[simp]
theorem truncIdx_truncIdx (y : PartialSum x) (i j : Ordinal)
    : (y.truncIdx i).truncIdx j = y.truncIdx (min i j) :=
  carrier_injective <| HahnSeries.truncIdx_truncIdx ..

@[simp]
theorem truncIdx_length (y : PartialSum x) : y.truncIdx y.length = y := by
  apply carrier_injective
  rw [carrier_truncIdx, truncIdx_of_ge]
  rfl

@[simp]
theorem truncIdx_lt_iff {y : PartialSum x} {i : Ordinal} : y.truncIdx i < y ↔ i < y.length := by
  simp [← length_lt_length]

theorem truncIdx_length_of_le {y z : PartialSum x} (h : y ≤ z) : z.truncIdx y.length = y := by
  have IH {i} (hi : i < y.length) : (z.truncIdx y.length).truncIdx i = y.truncIdx i := by
    have : y.truncIdx i < y := by simpa
    convert truncIdx_length_of_le (y := y.truncIdx i) (z := z) _ using 1
    · simp [min_comm]
    · exact (truncIdx_le y i).trans h
  refine carrier_injective (term_injective <| funext fun i ↦ ?_)
  obtain hi | hi := lt_or_ge i y.length
  · rw [term_eq_leadingTerm_sub, term_eq_leadingTerm_sub _ hi]
    · congr 3
      rw [← carrier_truncIdx, ← carrier_truncIdx, carrier_inj, IH hi]
    · simpa [hi] using hi.trans_le h
  · rw [term_of_ge (by simp [hi]), term_of_ge hi]
termination_by y

theorem length_injective : Function.Injective (length (x := x)) := by
  intro y z h
  rw [← truncIdx_length_of_le h.le, h, truncIdx_length]

@[simp]
theorem length_inj {y z : PartialSum x} : length y = length z ↔ y = z := length_injective.eq_iff

instance : LinearOrder (PartialSum x) where
  le_antisymm y z h₁ h₂ := by
    rw [← length_inj]
    exact h₁.antisymm h₂
  le_total y z := le_total y.length z.length
  toDecidableLE := Classical.decRel _

theorem exp_lt_exp
    {y z : PartialSum x} {i : Iio y.carrier.length} {j : Iio z.carrier.length} (h : i.val < j.val)
    : (z.carrier.exp j).val < (y.carrier.exp i).val := by
  obtain hyz | hyz := le_total y z
  all_goals
    rw [exp_congr (carrier_inj.2 (truncIdx_length_of_le hyz).symm), exp_congr (carrier_truncIdx ..),
      exp_truncIdx]
    simpa

theorem term_congr {y z : PartialSum x} {i : Ordinal} (hy : i < y.length) (hz : i < z.length)
    : term y.carrier i = term z.carrier i := by
  obtain hyz | hyz := le_total y z
    <;> rwa [← truncIdx_length_of_le hyz, carrier_truncIdx, term_truncIdx_of_lt]

theorem exp_congr {y z : PartialSum x} {i : Ordinal} (hy : i < y.length) (hz : i < z.length)
    : (exp y.carrier ⟨i, hy⟩).val = exp z.carrier ⟨i, hz⟩ := by
  rw [← wlog_term hy, ← wlog_term hz, term_congr hy hz]

theorem birthday_strictMono : StrictMono fun y : PartialSum x ↦ birthday y.carrier := by
  intro y z h
  dsimp
  rw [← truncIdx_length_of_le h.le]
  exact birthday_truncIdx_lt h

theorem birthday_le (y : PartialSum x) : birthday y.carrier ≤ birthday x := by
  cases x with
  | mk z
  rw [toSurreal_def']
  apply Fits.surrealBirthday_le
  constructor
  all_goals
    rw [moves_ofSets, forall_mem_image, forall_mem_truncSet]
    intro i hi r hr
    grw [Numeric.not_le, toIGame_succ_equiv (by simp), add_comm]
    first | rw [← IGame.lt_sub_iff_add_lt] | rw [← IGame.sub_lt_iff_lt_add]
    rw [← Surreal.mk_lt_mk]
    apply leadingTerm_mono.reflect_lt
    obtain ⟨⟨i, hi'⟩, rfl⟩ := eq_exp_of_mem_support hi
    rw [mk_sub, mk_toIGame, trunc_exp, ← term_eq_leadingTerm_sub _ hi', term_of_lt hi']
    simpa using hr

instance : Small.{u} (PartialSum x) := by
  refine small_of_injective (β := Iic x.birthday)
    (f := fun y ↦ ⟨_, mem_Iic.2 <| birthday_le y⟩)
    fun y z h ↦ birthday_strictMono.injective ?_
  simpa using h

/-- Auxiliary definition for the `SupSet` instance. -/
private def sSupAux (s : Set (PartialSum x)) : TermSeq where
  length := ⨆ x : s, x.val.length
  exp i :=
    haveI H := (lt_ciSup_iff' Ordinal.bddAbove_of_small).1 i.prop
    exp _ ⟨_, Classical.choose_spec H⟩
  coeff i :=
    haveI H := (lt_ciSup_iff' Ordinal.bddAbove_of_small).1 i.prop
    coeffIdx (Classical.choose H).val.carrier i
  exp_strictAnti _ _ h := exp_lt_exp h
  coeff_ne_zero i := by
    generalize_proofs H
    rw [ne_eq, coeffIdx_eq_zero_iff, not_le]
    exact Classical.choose_spec H

private theorem term_sSupAux
    {s : Set (PartialSum x)} {y : PartialSum x} {i : Ordinal}
    (hs : i < (sSupAux s).length) (hi : i < y.length)
    : term (sSupAux s) i = term y.carrier i := by
  unfold sSupAux at *
  generalize_proofs _ H _
  rw [TermSeq.term_toHahnSeries_of_lt, ← term_of_lt, term_congr hi]
  · exact H _
  · simpa using hs

private theorem truncIdx_sSupAux
    {s : Set (PartialSum x)} {y : PartialSum x} {i : Ordinal}
    (hs : i < (sSupAux s).length) (hy : i < y.length)
    : .truncIdx (sSupAux s) i = y.carrier.truncIdx i := by
  refine term_injective <| funext fun j ↦ ?_
  obtain hj | hj := lt_or_ge j i
  · rw [term_truncIdx_of_lt hj, term_truncIdx_of_lt hj, term_sSupAux (hj.trans hs) (hj.trans hy)]
  · rw [term_truncIdx_of_ge hj, term_truncIdx_of_ge hj]

/-- Directed union of partial sums. -/
@[no_expose]
instance : SupSet (PartialSum x) where
  sSup s := ⟨
    sSupAux s,
    fun hi ↦ by
      have hi' := TermSeq.length_toHahnSeries _ ▸ hi
      obtain ⟨⟨y, hy⟩, hy'⟩ := (lt_ciSup_iff' Ordinal.bddAbove_of_small).1 hi'
      rw [truncIdx_sSupAux hi' hy', term_sSupAux hi' hy', term_eq_leadingTerm_sub _ hy']
  ⟩

@[simp]
theorem length_sSup (s : Set (PartialSum x)) : (sSup s).length = ⨆ x : s, x.val.length :=
  TermSeq.length_toHahnSeries _

instance : CompleteSemilatticeSup (PartialSum x) where
  isLUB_sSup s := by
    refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · rw [← length_le_length, length_sSup]
      exact le_ciSup Ordinal.bddAbove_of_small (⟨y, hy⟩ : s)
    · rw [← length_le_length, length_sSup, ciSup_le_iff' Ordinal.bddAbove_of_small]
      simpa

instance : CompleteLattice (PartialSum x) := completeLatticeOfCompleteSemilatticeSup _

instance : CompleteLinearOrder (PartialSum x) where
  __ := LinearOrder.toBiheytingAlgebra _
  __ := instCompleteLattice
  __ := instLinearOrder

theorem leadingTerm_sub {y z : PartialSum x} (h : y < z)
    : (x - y.carrier).leadingTerm = leadingTerm (z.carrier - y.carrier) := by
  rw [← truncIdx_length_of_le h.le, carrier_truncIdx, ← z.term_eq_leadingTerm_sub h,
    leadingTerm_sub_truncIdx]

theorem mk_sub {y z : PartialSum x} (h : y < z)
    : ArchimedeanClass.mk (x - y.carrier) = .mk (z.carrier - y.carrier) := by
  rw [← mk_leadingTerm, leadingTerm_sub h, mk_leadingTerm]

theorem mk_le_mk_of_sub {x y : Surreal} (h : ArchimedeanClass.mk x ≤ ArchimedeanClass.mk (x - y))
    : ArchimedeanClass.mk x ≤ .mk y := by
  simpa using ArchimedeanClass.mk_left_le_mk_sub h

theorem mk_sub_strictMono
    : StrictMono fun y : PartialSum x ↦ ArchimedeanClass.mk (x - y.carrier) := by
  intro y z h
  obtain ⟨z, hz⟩ := z
  dsimp at *
  induction hz' : z.length using SuccOrder.prelimitRecOn generalizing y z with
  | succ i _ IH =>
    have hi : i < z.length := by simp [hz']
    have H : ArchimedeanClass.mk (x - z.truncIdx i) < .mk (x - z) := by
      conv_rhs => rw [toSurreal_of_length_le_add_one hz'.le, ← sub_sub]
      rw [hz hi]
      apply mk_lt_mk_sub_leadingTerm
      rwa [ne_eq, ← leadingTerm_eq_zero, ← hz hi, term_eq_zero, not_le]
    rw [← length_lt_length] at h
    have hy := h.trans_eq hz'
    rw [Order.lt_succ_iff] at hy
    obtain hy | hy := hy.eq_or_lt
    · obtain rfl := hy ▸ truncIdx_length_of_le h.le
      exact H
    · apply (IH _ (truncIdx ⟨z, hz⟩ i).term_eq_leadingTerm_sub (hy.trans_eq _) _).trans H
        <;> simp [length, hz']
  | isSuccPrelimit i hi IH =>
    subst hz'
    have hi' := hi.add_one_lt h
    apply (IH _ hi' _ (truncIdx ⟨z, hz⟩ (y.length + 1)).term_eq_leadingTerm_sub _ _).trans_le
    · apply mk_le_mk_of_sub
      rw [carrier_truncIdx, sub_sub_sub_cancel_left]
      simp_rw [← mk_leadingTerm (_ - _)]
      rwa [← hz, ← leadingTerm_sub_truncIdx]
    · rw [← length_lt_length]
      simpa [length]
    · simpa

theorem wlog_sub_lt {y : PartialSum x} (h : x ≠ y.carrier) (i)
    : (x - y.carrier).wlog < y.carrier.exp i := by
  obtain ⟨i, hi⟩ := i
  have hi' : (y.truncIdx i).length = i := by simpa using hi.le
  have hy := hi' ▸ hi
  rw [← wlog_term hi, term_eq_leadingTerm_sub _ hi, ← carrier_truncIdx, wlog_leadingTerm]
  exact wlog_lt_wlog_of_vlt (by simpa [sub_eq_zero]) (vlt_def.2 <| mk_sub_strictMono hy)

/-- An explicit formula for the successor of a partial sum. -/
private def succ' (y : PartialSum x) : PartialSum x where
  carrier := y.carrier + single (x - y.carrier).wlog (x - y.carrier).leadingCoeff
  term_eq_leadingTerm_sub {j} hj := by
    obtain hx | hx := eq_or_ne x y.carrier
    · simp_all [y.term_eq_leadingTerm_sub]
    obtain ⟨y, hy⟩ := y
    induction y using termSeqRecOn with
    | mk s
    have hr : (x - ↑ ↑s).leadingCoeff ≠ 0 := by simpa [sub_eq_zero]
    have he : ∀ i, (x - s).wlog < s.exp i := by simpa using wlog_sub_lt hx
    rw [← TermSeq.toHahnSeries_appendSingle hr he] at ⊢ hj
    rw [TermSeq.length_toHahnSeries, TermSeq.length_appendSingle, Order.lt_add_one_iff] at hj
    rw [TermSeq.term_toHahnSeries_of_lt (by simpa), TermSeq.coeff_appendSingle,
      ← TermSeq.toHahnSeries_trunc, TermSeq.trunc_appendSingle hj]
    split_ifs with h
    · subst h
      simp [leadingTerm]
    · have hj : j < s.length := hj.lt_of_ne h
      rw [TermSeq.toHahnSeries_trunc, ← hy (by simpa), term_of_lt (by simpa),
        TermSeq.coeffIdx_toHahnSeries_of_lt hj]
      grind

private theorem length_succ'_of_ne {y : PartialSum x} (h : x ≠ y.carrier)
    : (succ' y).length = y.length + 1 := by
  have h' : ¬ x - y.carrier = 0 := by rwa [sub_eq_zero]
  apply length_add_single
  · intro i hi
    obtain ⟨⟨i, hi⟩, rfl⟩ := eq_exp_of_mem_support hi
    exact wlog_sub_lt h _
  · rwa [ne_eq, leadingCoeff_eq_zero]

variable (x) in
/-- The longest partial sum is the one that we're looking for. -/
theorem coe_carrier_top : (⊤ : PartialSum x).carrier = x := by
  by_contra! h
  apply (le_top (a := succ' ⊤)).not_gt
  rw [← length_lt_length, length_succ'_of_ne h.symm, Order.lt_add_one_iff]

@[no_expose]
instance : SuccOrder (PartialSum x) :=
  .ofCore succ'
    (by
      intro y hy z
      rw [isMax_iff_eq_top] at hy
      rw [← length_lt_length, ← length_le_length, length_succ'_of_ne, Order.add_one_le_iff]
      contrapose hy
      rwa [← carrier_inj, ← toSurreal_inj, coe_carrier_top, eq_comm])
    (by simp [succ', coe_carrier_top])

@[simp]
theorem length_succ_of_ne_top (y : PartialSum x) (h : y ≠ ⊤) : (succ y).length = y.length + 1 := by
  apply length_succ'_of_ne
  conv_lhs => rw [← coe_carrier_top x]
  rwa [ne_eq, toSurreal_inj, carrier_inj, eq_comm]

@[simp]
theorem term_succ_length (y : PartialSum x)
    : (succ y).carrier.term y.length = (x - y.carrier).leadingTerm := by
  obtain rfl | hy := eq_top_or_lt_top y
  · rw [succ_top, coe_carrier_top, term_of_ge]
    · simp
    · rfl
  · rw [term_eq_leadingTerm_sub]
    · rw [← carrier_truncIdx, truncIdx_length_of_le]
      exact le_succ y
    · exact lt_succ_of_not_isMax hy.not_isMax

end PartialSum

variable {x y : Surreal}

/-- The *Conway normal form* of a surreal number. -/
@[coe]
def toHahnSeries (x : Surreal) : HahnSeries := (⊤ : PartialSum x).carrier

@[simp]
theorem toSurreal_toHahnSeries (x : Surreal) : x.toHahnSeries = x := PartialSum.coe_carrier_top x

@[simp]
theorem PartialSum.carrier_top (x : Surreal) : (⊤ : PartialSum x).carrier = x.toHahnSeries := (rfl)

@[simp]
theorem HahnSeries.toHahnSeries_toSurreal (x : HahnSeries) : x.toSurreal.toHahnSeries = x := by
  apply HahnSeries.toSurreal_strictMono.injective
  rw [toSurreal_toHahnSeries]

/-- {name}`Surreal.toHahnSeries` as an {name}`OrderIso`. -/
@[simps!, expose]
def toHahnSeriesOrderIso : Surreal ≃o HahnSeries :=
  .symm {
    toFun := HahnSeries.toSurreal
    invFun := toHahnSeries
    left_inv := HahnSeries.toHahnSeries_toSurreal
    right_inv := toSurreal_toHahnSeries
    map_rel_iff' := HahnSeries.toSurreal_le_toSurreal_iff
  }

theorem toHahnSeries_strictMono : StrictMono toHahnSeries := toHahnSeriesOrderIso.strictMono

@[simp, norm_cast]
theorem toHahnSeries_lt_toHahnSeries_iff : toHahnSeries x < toHahnSeries y ↔ x < y :=
  toHahnSeries_strictMono.lt_iff_lt

@[simp, norm_cast]
theorem toHahnSeries_le_toHahnSeries_iff : toHahnSeries x ≤ toHahnSeries y ↔ x ≤ y :=
  toHahnSeries_strictMono.le_iff_le

@[simp, norm_cast]
theorem toHahnSeries_inj : toHahnSeries x = toHahnSeries y ↔ x = y :=
  toHahnSeries_strictMono.injective.eq_iff

theorem toHahnSeries_eq {x : Surreal} {y : HahnSeries} (h : y.toSurreal = x)
    : x.toHahnSeries = y := by
  rw [← h, y.toHahnSeries_toSurreal]

theorem HahnSeries.toSurreal_eq {x : HahnSeries} {y : Surreal} (h : y.toHahnSeries = x)
    : x.toSurreal = y := by
  rw [← h, y.toSurreal_toHahnSeries]

@[simp, norm_cast]
theorem toHahnSeries_realCast (r : ℝ) : toHahnSeries r = .single 0 r := toHahnSeries_eq (by simp)

@[simp, norm_cast]
theorem toHahnSeries_ratCast (q : ℚ) : toHahnSeries q = .single 0 q :=
  mod_cast toHahnSeries_realCast q

@[simp, norm_cast]
theorem toHahnSeries_intCast (n : ℤ) : toHahnSeries n = .single 0 n :=
  mod_cast toHahnSeries_realCast n

@[simp, norm_cast]
theorem toHahnSeries_natCast (n : ℕ) : toHahnSeries n = .single 0 n :=
  mod_cast toHahnSeries_realCast n

@[simp, norm_cast]
theorem toHahnSeries_zero : toHahnSeries 0 = 0 := by simpa using toHahnSeries_natCast 0

@[simp]
theorem toHahnSeries_wpow (x : Surreal) : toHahnSeries (ω^ x) = .single x 1 :=
  toHahnSeries_eq (by simp)

@[simp, norm_cast]
theorem toHahnSeries_one : toHahnSeries 1 = 1 := by simpa using toHahnSeries_wpow 0

@[simp, norm_cast]
theorem toHahnSeries_eq_zero {x : Surreal} : toHahnSeries x = 0 ↔ x = 0 := by
  rw [← toHahnSeries_zero, toHahnSeries_inj]

@[simp, norm_cast]
theorem toHahnSeries_eq_one {x : Surreal} : toHahnSeries x = 1 ↔ x = 1 := by
  rw [← toHahnSeries_one, toHahnSeries_inj]

end Surreal
end

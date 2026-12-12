/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Game.Canonical
public import CombinatorialGames.Surreal.Birthday.Dyadic
public import CombinatorialGames.Surreal.Cut.Birthday
public import CombinatorialGames.Surreal.Cut.Infty

import CombinatorialGames.Mathlib.WithTop

/-!
# Birthday of infinity

We prove that `∞` is larger than all cuts of finite birthday (excluding `⊤`) and as such, that its
birthday is exactly `ω`.
-/

theorem NatOrdinal.withTop_lt_omega0 {x : WithTop NatOrdinal} :
    x < of .omega0 ↔ ∃ n : ℕ, x = n := by
  cases x with
  | top => simp
  | coe x => simpa using NatOrdinal.lt_omega0

public section

open Ordinal

namespace Surreal
namespace Cut

theorem mem_left_infty_of_birthday_lt {a : Surreal} (ha : a.birthday < NatOrdinal.of ω) :
    a ∈ ∞.left := by
  obtain ⟨q, rfl⟩ := birthday_lt_omega0_iff.1 ha
  exact ratCast_mem_left_infty _

theorem lt_infty_of_birthday_lt {x : Cut}
    (hx : x.birthday < NatOrdinal.of ω) (hx' : x ≠ ⊤) : x < ∞ := by
  obtain ⟨s, rfl | rfl, hs⟩ := birthday_eq_sSup_birthday x <;> rw [← hs] at hx
  · obtain rfl | ⟨x, hxs⟩ := s.eq_empty_or_nonempty
    · simp at hx'
    · apply (sInf_le (Set.mem_image_of_mem _ hxs)).trans_lt
      rw [leftSurreal_lt_iff]
      apply mem_left_infty_of_birthday_lt
      grw [← Order.add_one_le_iff, ← WithTop.coe_le_coe, ← hx]
      exact le_sSup <| Set.mem_image_of_mem _ hxs
  · obtain ⟨n, hn⟩ := NatOrdinal.withTop_lt_omega0.1 hx
    apply (rightSurreal_natCast_lt_infty n).trans_le'
    simp only [sSup_le_iff, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      OrderEmbedding.le_iff_le]
    intro a ha
    grw [le_toSurreal_birthday a, NatOrdinal.toSurreal_le_natCast, ← WithTop.coe_le_coe,
      Order.le_add_one a.birthday, WithTop.coe_natCast, ← hn]
    exact le_sSup (Set.mem_image_of_mem _ ha)

@[simp]
theorem birthday_infty : ∞.birthday = NatOrdinal.of ω := by
  apply le_antisymm
  · grw [← iSup_rightSurreal_natCast, birthday_iSup_rightSurreal_le]
    simp
  · by_contra! h
    exact (lt_infty_of_birthday_lt h infty_lt_top.ne).false

open IGame in
private theorem _root_.IGame.IsUndominated.infty_aux {x : IGame} (hx : x.IsUndominated) :
    leftGame (.mk x) < ∞ ∧ -∞ < rightGame (.mk x) := by
  constructor
  · obtain hy | ⟨y, hy⟩ := xᴸ.eq_empty_or_nonempty
    · sorry
    sorry
  · sorry

end Cut
end Surreal
end

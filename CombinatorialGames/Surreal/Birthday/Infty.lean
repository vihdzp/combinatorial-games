/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import CombinatorialGames.Surreal.Birthday.Dyadic
public import CombinatorialGames.Surreal.Cut.Birthday
public import CombinatorialGames.Surreal.Cut.Infty

/-!
# Least infinite cut

We define the cut `∞` as the smallest cut which is larger than all natural numbers, and provide a
basic API.
-/

public section

open Ordinal

namespace Surreal
namespace Cut

theorem mem_left_infty_of_birthday_lt {a : Surreal} (ha : a.birthday < NatOrdinal.of ω) 

theorem lt_infty_of_birthday_lt {x : Cut}
    (hx : x.birthday < NatOrdinal.of ω) (hx' : x ≠ ⊤) : x < ∞ := by
  obtain ⟨s, rfl | rfl, hs⟩ := birthday_eq_sSup_birthday x
  · obtain rfl | ⟨x, hx⟩ := s.eq_empty_or_nonempty
    · simp at hx'
    · apply (sInf_le (Set.mem_image_of_mem _ hx)).trans_lt
      simp
  sorry

end Cut
end Surreal
end

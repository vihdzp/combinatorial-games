/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import CombinatorialGames.Game.Graph

/-!
# State-level bisimulation of game graphs

The obligations are on the source states, before converting them to `LGame`.
Both players' options must match in both directions. No termination hypothesis,
enumeration of paths, or bijection between the sets of states is required.

This is structural game equality, not equivalence of games with terminal scores.
-/

public noncomputable section

universe u v w

namespace GameGraph

variable {α : Type v} {β : Type w} {c : GameGraph α} {d : GameGraph β}

/-- A state relation matching every option of either player in both directions. -/
structure Bisimulation (r : α → β → Prop) : Prop where
  forth : ∀ {a b}, r a b → ∀ p, ∀ a' ∈ c.moves p a,
    ∃ b' ∈ d.moves p b, r a' b'
  back : ∀ {a b}, r a b → ∀ p, ∀ b' ∈ d.moves p b,
    ∃ a' ∈ c.moves p a, r a' b'

variable [∀ p a, Small.{u} (c.moves p a)] [∀ p b, Small.{u} (d.moves p b)]

/-- A bisimulation of source states induces equality of their loopy games. -/
theorem toLGame_eq_of_bisimulation (r : α → β → Prop)
    (h : Bisimulation (c := c) (d := d) r) {a b} (hab : r a b) :
    c.toLGame a = d.toLGame b := by
  apply LGame.eq_of_bisim
    (fun x y ↦ ∃ a b, r a b ∧ c.toLGame a = x ∧ d.toLGame b = y) ?_
    ⟨a, b, hab, rfl, rfl⟩
  rintro _ _ ⟨a, b, hab, rfl, rfl⟩ p
  let s : Set (LGame.{u} × LGame.{u}) :=
    {xy | ∃ a' b', a' ∈ c.moves p a ∧ b' ∈ d.moves p b ∧ r a' b' ∧
      c.toLGame a' = xy.1 ∧ d.toLGame b' = xy.2}
  refine ⟨s, ?_, ?_, ?_⟩
  · ext x
    rw [moves_toLGame]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨a', b', ha', hb', hr, hx, hy⟩, rfl⟩
      exact ⟨a', ha', hx⟩
    · rintro ⟨a', ha', rfl⟩
      obtain ⟨b', hb', hr⟩ := h.forth hab p a' ha'
      exact ⟨(c.toLGame a', d.toLGame b'), ⟨a', b', ha', hb', hr, rfl, rfl⟩, rfl⟩
  · ext y
    rw [moves_toLGame]
    constructor
    · rintro ⟨⟨x, y⟩, ⟨a', b', ha', hb', hr, hx, hy⟩, rfl⟩
      exact ⟨b', hb', hy⟩
    · rintro ⟨b', hb', rfl⟩
      obtain ⟨a', ha', hr⟩ := h.back hab p b' hb'
      exact ⟨(c.toLGame a', d.toLGame b'), ⟨a', b', ha', hb', hr, rfl, rfl⟩, rfl⟩
  · rintro ⟨x, y⟩ ⟨a', b', ha', hb', hr, hx, hy⟩
    exact ⟨a', b', hr, hx, hy⟩

/-- An option-preserving map may merge states; injectivity is unnecessary. -/
theorem toLGame_map (f : α → β)
    (hf : ∀ p a, d.moves p (f a) = f '' c.moves p a) (a : α) :
    d.toLGame (f a) = c.toLGame a := by
  symm
  apply toLGame_eq_of_bisimulation (fun a b ↦ f a = b) ?_ rfl
  constructor
  · intro a b hab p a' ha'
    refine ⟨f a', ?_, rfl⟩
    rw [← hab, hf]
    exact ⟨a', ha', rfl⟩
  · intro a b hab p b' hb'
    rw [← hab, hf] at hb'
    rcases hb' with ⟨a', ha', heq⟩
    exact ⟨a', ha', heq⟩

end GameGraph
end

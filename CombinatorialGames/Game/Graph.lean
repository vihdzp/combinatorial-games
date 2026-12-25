/-
Copyright (c) 2025 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios, Junyan Xu
-/
module

public import CombinatorialGames.Game.Classes
public import CombinatorialGames.Game.Loopy.IGame

/-!
# Combinatorial games from a type of states

In the literature, mathematicians often describe games as graphs, consisting of a set of states, as
well as move relations for the left and right players. We define a structure
{name (scope := "CombinatorialGames.Game.Graph")}`GameGraph` which facilitates this construction,
bundling the left and right set functions along with the type, as well as functions
{name (scope := "CombinatorialGames.Game.Graph")}`GameGraph.toLGame` and
{name (scope := "CombinatorialGames.Game.Graph")}`GameGraph.toIGame` which turn them into the
appropriate type of game.

Mathematically, {name (scope := "CombinatorialGames.Game.Graph")}`GameGraph.toLGame` is nothing but
the corecursor on loopy games, while
{name (scope := "CombinatorialGames.Game.Graph")}`GameGraph.toIGame` is defined inductively.

## Design notes

When working with any "specific" game (nim, domineering, etc.) you can use
{name (scope := "CombinatorialGames.Game.Graph")}`GameGraph` to set up the basic theorems and
definitions, but the intent is that you're not working with
{name (scope := "CombinatorialGames.Game.Graph")}`GameGraph` directly most of the time.
-/

universe u v w

public noncomputable section

open IGame Set

variable {α : Type v}

/--
A game graph is a type of states endowed with move sets for the left and right players.

You can use `GameGraph.toLGame` and `GameGraph.toIGame` to turn this structure into the
appropriate game type.
-/
structure GameGraph (α : Type v) : Type v where
  /-- The sets of options for the players. -/
  moves : Player → α → Set α

namespace GameGraph
variable {c : GameGraph.{v} α} {p : Player}

variable [H : ∀ p a, Small.{u} (c.moves p a)]

/-! ## Loopy games -/

variable (c) in
/-- Turns a state of a `GameGraph` into an `LGame`. -/
def toLGame (a : α) : LGame.{u} := .corec c.moves a

variable (c p) in
@[simp]
theorem moves_toLGame (a : α) : (c.toLGame a).moves p = c.toLGame '' c.moves p a :=
  LGame.moves_corec ..

theorem toLGame_def' (a : α) : c.toLGame a = !{fun p ↦ c.toLGame '' c.moves p a} := by ext p; simp

theorem toLGame_def (a : α)
    : c.toLGame a = !{c.toLGame '' c.moves left a | c.toLGame '' c.moves right a} := by
  ext p; cases p <;> simp

theorem mem_moves_toLGame_of_mem {a b : α} (hab : b ∈ c.moves p a)
    : c.toLGame b ∈ (c.toLGame a).moves p := by
  rw [moves_toLGame]
  exact ⟨b, hab, rfl⟩

theorem neg_toLGame (h : c.moves left = c.moves right) (a : α) : - c.toLGame a = c.toLGame a := by
  simp_rw [toLGame, LGame.neg_corec_apply]; congr; ext p; cases p <;> simp [h]

variable {β : Type w} {d : GameGraph β}

variable (c d) in
/--
A bisimulation between states in a game graph, defined analogously as it is for loopy games. See
`LGame.Bisimulation`.
-/
def Bisimulation (r : α → β → Prop) : Prop :=
  ∀ x y,
    r x y
      → ∀ p, ∃ s : Set (α × β),
        Prod.fst '' s = c.moves p x ∧ Prod.snd '' s = d.moves p y ∧ ∀ z ∈ s, r z.1 z.2

omit H in
theorem bisimulation_iff (r : α → β → Prop)
    : Bisimulation c d r
      ↔ ∀ x y,
        r x y
          → ∀ p,
            (∀ a ∈ c.moves p x, ∃ b ∈ d.moves p y, r a b)
              ∧ (∀ b ∈ d.moves p y, ∃ a ∈ c.moves p x, r a b) := by
  refine ⟨fun H x y hxy p ↦ ?_, fun H x y hxy p ↦ ?_⟩
  · have := H x y hxy p
    grind
  · refine ⟨{z | z.1 ∈ c.moves p x ∧ z.2 ∈ d.moves p y ∧ r z.1 z.2}, ?_, ?_, fun _ hz ↦ hz.2.2⟩
      <;> (ext; simp; grind)

variable [∀ p b, Small.{u} (d.moves p b)] in
theorem Bisimulation.toLGame_eq (r : α → β → Prop) (H : Bisimulation c d r) {a b} (hab : r a b)
    : c.toLGame a = d.toLGame b := by
  refine LGame.Bisimulation.eq
    (fun x y ↦ ∃ a b, r a b ∧ c.toLGame a = x ∧ d.toLGame b = y)
    ?_ ⟨a, b, hab, rfl, rfl⟩
  rintro _ _ ⟨a, b, hab, rfl, rfl⟩ p
  obtain ⟨s, hs⟩ := H a b hab p
  refine ⟨(fun x ↦ (c.toLGame x.1, d.toLGame x.2)) '' s, ?_⟩
  simp
  grind

theorem toLGame_map
    [∀ p b, Small.{u} (d.moves p b)]
    (f : α → β) (hf : ∀ p a, d.moves p (f a) = f '' c.moves p a)
    (a : α)
    : d.toLGame (f a) = c.toLGame a := by
  refine Bisimulation.toLGame_eq (fun a b ↦ f a = b) ?_ rfl |> .symm
  rw [bisimulation_iff]
  intro a b hab p
  rw [← hab, hf]
  constructor
  · intro a' ha'
    exact ⟨f a', ⟨a', ha', rfl⟩, rfl⟩
  · rintro b' ⟨a', ha', rfl⟩
    exact ⟨a', ha', rfl⟩

/-! ## Well-founded games -/

/--
A game graph is well-founded if from every position
there is no infinite sequence of (not necessarily alternating) left and right moves.
-/
protected class WellFounded (c : GameGraph α) where
  wf (c) : WellFounded fun a b => ∃ p, a ∈ c.moves p b

attribute [instance] WellFounded.wf

omit H in
theorem WellFounded.of_subrelation
    (r : α → α → Prop) [WellFounded r] (hr : ∀ a b p, a ∈ c.moves p b → r a b)
    : c.WellFounded := by
  constructor
  refine Subrelation.isWellFounded (r := r) ?_
  simpa only [Subrelation, forall_exists_index]

variable [c.WellFounded]

variable (c) in
/--
*Conway recursion*: build data for a game by recursively building it on its
left and right sets.
-/
@[elab_as_elim]
def moveRecOn
    {motive : α → Sort*} (x) (ind : Π x : α, (∀ p, Π y ∈ c.moves p x, motive y) → motive x)
    : motive x :=
  (WellFounded.wf c).fix (fun x IH ↦ ind x fun _ _ h ↦ IH _ ⟨_, h⟩) x

omit H in
theorem moveRecOn_eq
    {motive : α → Sort*} (x) (ind : Π x : α, (∀ p, Π y ∈ c.moves p x, motive y) → motive x)
    : c.moveRecOn x ind = ind x fun _ y _ ↦ c.moveRecOn y ind := by
  rw [moveRecOn, WellFounded.fix_eq]
  rfl

variable (c) in
/-- Turns a position in a {name}`GameGraph` into an {name}`IGame`. -/
def toIGame (a : α) : IGame.{u} :=
  c.moveRecOn a fun x IH ↦ !{fun p ↦ .range fun b : c.moves p x ↦ IH p b b.prop}

theorem toIGame_def' (a : α) : c.toIGame a = !{fun p ↦ c.toIGame '' c.moves p a} := by
  rw [toIGame, moveRecOn_eq]; simp only [toIGame, image_eq_range]

theorem toIGame_def (a : α)
    : c.toIGame a = !{c.toIGame '' c.moves left a | c.toIGame '' c.moves right a} := by
  rw [toIGame_def', ofSets_eq_ofSets_cases]

variable (c p) in
@[simp]
theorem moves_toIGame (a : α) : (c.toIGame a).moves p = c.toIGame '' c.moves p a := by
  rw [toIGame_def']; simp

theorem mem_moves_toIGame_of_mem {a b : α} (hab : b ∈ c.moves p a)
    : c.toIGame b ∈ (c.toIGame a).moves p := by
  rw [moves_toIGame]
  exact ⟨b, hab, rfl⟩

variable (c) in
@[simp]
theorem toLGame_toIGame (a : α) : (c.toIGame a).toLGame = c.toLGame a := by
  refine c.moveRecOn a fun b IH ↦ ?_
  ext x
  rw [moves_toLGame, IGame.moves_toLGame, moves_toIGame]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (IH _ _ hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, mem_image_of_mem _ hx, IH _ _ hx⟩

theorem neg_toIGame (h : c.moves left = c.moves right) (a : α) : - c.toIGame a = c.toIGame a := by
  rw [← IGame.toLGame.injective.eq_iff]
  simpa using neg_toLGame h a

theorem impartial_toIGame (h : c.moves left = c.moves right) (a : α) : Impartial (c.toIGame a) := by
  refine c.moveRecOn a fun b IH ↦ ?_
  rw [impartial_def, neg_toIGame h]
  simp_all

end GameGraph
end

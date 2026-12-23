/-
Copyright (c) 2025 Aaron Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Liu, Violeta Hernández Palacios, Yuyang Zhao
-/
module

public import CombinatorialGames.Game.Player
public import Mathlib.Data.QPF.Univariate.Basic

import Mathlib.Logic.Small.Set

/-!
# Game functor

The type of games {name (scope := "CombinatorialGames.Game.IGame")}`IGame` is an inductive type,
with a single constructor `ofSets` taking in two small sets of games (one for each player) and
outputting a new game. This suggests the definition:

```lean +error
inductive IGame : Type (u + 1)
  | ofSets (st : Player → Set IGame) [∀ p, Small.{u} (st p)] : IGame.{u}
```

However, the kernel does not accept this, as `Set IGame = IGame → Prop` contains a non-positive
occurence of {name (scope := "CombinatorialGames.Game.IGame")}`IGame` (see
{url}`https://counterexamples.org/strict-positivity.html` for an explanation of what this is and why
it's disallowed). We can get around this technical limitation using the machinery of {name}`QPF`s
(quotients of polynomial functors). We define a functor
{name (scope := "CombinatorialGames.Game.Functor")}`GameFunctor` by

```lean
def GameFunctor (α : Type (u + 1)) : Type (u + 1) :=
  {st : Player → Set α // ∀ p, Small.{u} (st p)}
```

We can prove that this is a {name}`QPF`, which then allows us to build its initial algebra through
{name}`QPF.Fix`, which is exactly the inductive type
{name (scope := "CombinatorialGames.Game.IGame")}`IGame`. As a bonus, we're able to describe the
coinductive type of loopy games {name (scope := "CombinatorialGames.Game.Loopy.Basic")}`LGame` as
the final coalgebra {name}`QPF.Cofix` of the exact same functor.

For more information on this approach to defining games, see
{cite "honsell2011"}[Honsell and Lenisa]. Note that their "hypergames" are what we call loopy games.
-/

universe u

public section

/-! ## Game functor -/

/--
The functor from a type into the subtype of small pairs of sets in that type.

This is the quotient of a polynomial functor. The type `IGame` of well-founded games is defined as
the initial algebra of that {name}`QPF`, while the type `LGame` of loopy games is defined as its
final coalgebra.

In other words, `IGame` and `LGame` have the following descriptions (which don't work verbatim due
to various Lean limitations):

```lean +error
inductive IGame : Type (u + 1)
  | ofSets (st : Player → Set IGame) [∀ p, Small.{u} (st p)] : IGame.{u}

coinductive LGame : Type (u + 1)
  | ofSets (st : Player → Set IGame) [∀ p, Small.{u} (st p)] : LGame.{u}
```
-/
abbrev GameFunctor (α : Type (u + 1)) : Type (u + 1) := {s : Player → Set α // ∀ p, Small.{u} (s p)}

namespace GameFunctor

@[ext]
theorem ext {α : Type (u + 1)} {x y : GameFunctor α} : x.val = y.val → x = y := Subtype.ext

instance {α : Type (u + 1)} (x : GameFunctor α) (p : Player) : Small.{u} (x.val p) := x.prop p

instance : Functor GameFunctor where
  map f s := ⟨(f '' s.val ·), fun _ ↦ by infer_instance⟩

theorem map_def {α β} (f : α → β) (s : GameFunctor α)
    : f <$> s = ⟨(f '' s.val ·), fun _ ↦ by infer_instance⟩ :=
  rfl

noncomputable instance : QPF GameFunctor where
  P := ⟨Player → Type u, fun x ↦ Σ p, PLift (x p)⟩
  abs x := ⟨fun p ↦ Set.range (x.2 ∘ .mk p ∘ PLift.up), fun _ ↦ by infer_instance⟩
  repr x := ⟨fun p ↦ Shrink (x.val p), Sigma.rec (fun _ y ↦ ((equivShrink _).symm y.down).val)⟩
  abs_repr x := by ext; simp [← (equivShrink _).exists_congr_right]
  abs_map f := by intro ⟨x, f⟩; ext; simp [PFunctor.map, map_def]; rfl

end GameFunctor

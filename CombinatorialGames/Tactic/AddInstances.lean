/-
Copyright (c) 2025 Aaron Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Liu, František Silváši
-/
module -- shake: keep-all

public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Assert

set_option doc.verso.suggestions true

/-!
# Eagerly add instances

Many definitions in game theory are hereditary. For instance, all options of a numeric game are
themselves numeric, all options of an imprtial game are themselves impartial, etc.

The definition {name (scope := "CombinatorialGames.Tactic.AddInstances")}`addInstances` provides a
tactic which will eagerly apply all passed functions to all of the hypotheses, creating new ones in
the process. The intended usage of this is to, for instance, apply
{name (scope := "CombinatorialGames.Game.Classes")}`IGame.Numeric.of_mem_moves` to all hypotheses,
and thus build all possible
{name (scope := "CombinatorialGames.Game.Classes") (full := IGame.Numeric)}`Numeric` instances.
-/

open Lean Meta Elab Tactic

meta def instances (constants : Array Name) (goal : MVarId) : MetaM (Option MVarId) :=
  goal.withContext do
    let mut goal := goal
    for h in ← getLCtx do
      if h.isImplementationDetail then continue
      ⟨_, goal⟩ ←
        goal.assertHypotheses =<< constants.filterMapM fun c => do
          let hc ← try mkAppM c #[h.toExpr] catch _ => return none
          return some { userName := ← mkFreshUserName `inst, type := ← inferType hc, value := hc }
    return goal

/--
A tactic that eagerly adds instances by applying the functions in {name}`constants` to every
hypothesis.
-/
public meta def addInstances (constants : Array Name) : TacticM Unit :=
  liftMetaTactic1 (instances constants)

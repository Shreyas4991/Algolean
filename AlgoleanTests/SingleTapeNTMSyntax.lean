/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Models.SingleTapeNTMSyntax
public import Algolean.Models.SingleTapeTMSyntax

/-!
# Nondeterministic syntax and coexistence with deterministic blocks

Instruction notation must infer its machine even for dependent state labels. Nested blocks
choose their own machine, and opening both scopes must preserve the meaning of each language.
-/

@[expose] public section

namespace AlgoleanTests.SingleTapeNTMSyntax

open Algolean.Algorithms Cslib Cslib.Turing
open scoped NTMQuery

/-- Finite control for checking notation and displayed programs. -/
abbrev machine : SingleTapeTM Bool where
  State := Bool
  q₀ := true
  tr _ symbol := (⟨symbol, none⟩, none)

/-- info: fun symbol ↦ tape ←ₜ symbol : Option Bool → NTMQuery machine Unit -/
#guard_msgs in
#check fun (symbol : Option Bool) => NTMQuery.write (tm := machine) symbol

/-- info: fun label ↦ state ←ₜ label : machine.State → NTMQuery machine Unit -/
#guard_msgs in
#check fun (label : machine.State) => NTMQuery.update (tm := machine) label

/-- info: fun direction ↦ moveₜ direction : Dir → NTMQuery machine Unit -/
#guard_msgs in
#check fun (direction : Algolean.Algorithms.Dir) => NTMQuery.move (tm := machine) direction

/--
info: fun condition yes no ↦ do
  ifₜ condition then
    yes
  else
    no : TMCondition machine →
  Prog (NTMQuery machine) Unit → Prog (NTMQuery machine) Unit → Prog (NTMQuery machine) Unit
-/
#guard_msgs in
#check fun (condition : TMCondition machine) (yes no : Prog (NTMQuery machine) Unit) =>
  NTMQuery.branch condition yes no

/--
info: fun condition body ↦ do
  whileₜ condition do
    body : TMCondition machine → Prog (NTMQuery machine) Unit → Prog (NTMQuery machine) Unit
-/
#guard_msgs in
#check fun (condition : TMCondition machine) (body : Prog (NTMQuery machine) Unit) =>
  NTMQuery.whileLoop condition body

/--
info: fun left right ↦ do
  chooseₜ
    left
  orₜ
    right : Prog (NTMQuery machine) Unit → Prog (NTMQuery machine) Unit → Prog (NTMQuery machine) Unit
-/
#guard_msgs in
#check fun (left right : Prog (NTMQuery machine) Unit) => NTMQuery.choose left right

-- A nested NTM block keeps its own machine and state-label type.
example : (do [NTMQuery machine]
    let other := do [NTMQuery (SingleTapeTM.idComputer (Symbol := Bool))]
      state ←ₜ ()
    let _ := other
    moveₜ .Stop) = FreeM.lift (.move .Stop : NTMQuery machine Unit) := rfl

section BothScopes

open scoped TMQuery NTMQuery

-- The two languages remain distinct when their instruction notations are both available.
example : (do [TMQuery machine]
    state ←ₜ false
    moveₜ .Stop) = (do
      FreeM.lift (TMQuery.update (tm := machine) false)
      FreeM.lift (TMQuery.move (tm := machine) .Stop)) := rfl

example : (do [NTMQuery machine]
    state ←ₜ false
    moveₜ .Stop) = (do
      FreeM.lift (NTMQuery.update (tm := machine) false)
      FreeM.lift (NTMQuery.move (tm := machine) .Stop)) := rfl

-- A deterministic block may contain a separately constructed NTM program as a Lean value.
example : (do [TMQuery machine]
    let other := do [NTMQuery (SingleTapeTM.idComputer (Symbol := Bool))]
      state ←ₜ ()
    let _ := other
    moveₜ .Stop) = FreeM.lift (.move .Stop : TMQuery machine Unit) := rfl

example : (do [NTMQuery machine]
    let other := do [TMQuery (SingleTapeTM.idComputer (Symbol := Bool))]
      state ←ₜ ()
    let _ := other
    moveₜ .Stop) = FreeM.lift (.move .Stop : NTMQuery machine Unit) := rfl

-- Conditions, branches, and loops also resolve to the block's query language.
example : (do [TMQuery machine]
    ifₜ notₜ tape =ₜ none then
      whileₜ (state =ₜ some true) do
        state ←ₜ false
    else
      moveₜ .Stop) = TMQuery.branch (tm := machine) (.not (.tapeIs none))
      (TMQuery.whileLoop (.stateIs (some true)) (FreeM.lift (.update false)))
      (FreeM.lift (.move .Stop)) := rfl

example : (do [NTMQuery machine]
    ifₜ notₜ tape =ₜ none then
      whileₜ (state =ₜ some true) do
        chooseₜ
          state ←ₜ false
        orₜ
          moveₜ .Stop
    else
      tape ←ₜ some true) = NTMQuery.branch (tm := machine) (.not (.tapeIs none))
      (NTMQuery.whileLoop (.stateIs (some true))
        (NTMQuery.choose (FreeM.lift (.update false)) (FreeM.lift (.move .Stop))))
      (FreeM.lift (.write (some true))) := rfl

end BothScopes
end AlgoleanTests.SingleTapeNTMSyntax

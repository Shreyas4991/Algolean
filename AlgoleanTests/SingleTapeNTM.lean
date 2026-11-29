/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Models.SingleTapeNTM.Solves
public import Algolean.Models.SingleTapeNTMSyntax

/-!
# Branches, nested choices, and unfinished computations

These examples check that choices affect the run while remaining hidden from the program,
that each choice consumes its own bit, and that a looping branch cannot be discarded merely
because another branch accepts.
-/

@[expose] public section

namespace AlgoleanTests.SingleTapeNTM

open Algolean.Algorithms Cslib Cslib.Turing
open NTMQuery
open scoped NTMQuery

/-- Finite control for the example programs. -/
abbrev machine : SingleTapeTM Bool where
  State := Bool
  q₀ := true
  tr _ symbol := (⟨symbol, none⟩, none)

/-- A write reuses the existing deterministic instruction. -/
def writeBit (bit : Bool) : Prog (NTMQuery machine) Unit := do [NTMQuery machine]
  tape ←ₜ some bit

/-- Either output is possible on the empty input. -/
def eitherBit : Prog (NTMQuery machine) Unit := do [NTMQuery machine]
  chooseₜ
    writeBit true
  orₜ
    writeBit false

example : (execute (fun _ => true) 2 eitherBit (NTMState.init machine [])).map
    (fun (result, final) =>
      (final.machine.machine.config.BiTape.head, result.tell.steps, final.machine.choiceIndex)) =
    some (some true, 1, 1) := rfl

example : (execute (fun _ => false) 2 eitherBit (NTMState.init machine [])).map
    (fun (result, final) =>
      (final.machine.machine.config.BiTape.head, result.tell.steps, final.machine.choiceIndex)) =
    some (some false, 1, 1) := rfl

-- A choice and a write require two interpreter steps, though only the choice is charged time.
example : execute (fun _ => true) 1 eitherBit (NTMState.init machine []) = none := rfl

/-- The inner choice consumes the second bit, rather than reusing the first. -/
def nested : Prog (NTMQuery machine) Unit := do [NTMQuery machine]
  chooseₜ
    eitherBit
  orₜ
    writeBit true

example : (execute (fun n => n == 0) 3 nested (NTMState.init machine [])).map
    (fun (result, final) =>
      (final.machine.machine.config.BiTape.head, result.tell.steps, final.machine.choiceIndex)) =
    some (some false, 2, 2) := rfl

/-- A loop can choose whether to move right or change its control state to exit. -/
def moveOrExit : Prog (NTMQuery machine) Unit := do [NTMQuery machine]
  whileₜ (state =ₜ some true) do
    chooseₜ
      moveₜ .Right
    orₜ
      state ←ₜ false

example : (execute (fun n => n == 0) 7 moveOrExit (NTMState.init machine [])).map
    (fun (result, final) =>
      (result.tell.steps, final.machine.machine.spaceUsed, final.machine.machine.headPos,
        final.machine.machine.config.state, final.machine.choiceIndex)) =
    some (3, 2, 1, some false, 2) := rfl

/-- The tape test does not consume a choice bit before entering its chosen block. -/
def testThenChoose : Prog (NTMQuery machine) Unit := do [NTMQuery machine]
  ifₜ tape =ₜ none then
    eitherBit
  else
    writeBit true

example : (execute (fun n => n == 0) 3 testThenChoose (NTMState.init machine [])).map
    (fun (result, final) =>
      (final.machine.machine.config.BiTape.head, result.tell.steps, final.machine.choiceIndex)) =
    some (some true, 1, 1) := rfl

/-- An empty loop keeps its condition true forever on the empty input. -/
def forever : Prog (NTMQuery machine) Unit := do [NTMQuery machine]
  whileₜ (tape =ₜ none) do
    pure ()

/-- No amount of interpreter fuel completes this loop, even though it makes no head moves. -/
theorem forever_runs_out (choices : ℕ → Bool) (fuel index : ℕ) :
    execute choices fuel forever ⟨TMState.init machine [], index⟩ = none := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    simpa [forever, execute_while_succ, TMCondition.eval, TMState.init,
      SingleTapeTM.initCfg, BiTape.mk₁, BiTape.nil] using ih

/-- One branch accepts; the other never finishes. -/
def oneAcceptsOneLoops : Prog (NTMQuery machine) Unit := do [NTMQuery machine]
  chooseₜ
    writeBit true
  orₜ
    forever

theorem partial_accepts : Accepts oneAcceptsOneLoops [] [true] := by
  refine ⟨fun _ => true, ⟨1, 0⟩,
    ⟨(TMState.init machine []).write (some true), 1⟩, ⟨2, rfl⟩, rfl⟩

/-- An accepting branch does not excuse another branch that runs forever. -/
theorem partial_not_runsWithin (time space : ℕ → ℕ) :
    ¬RunsWithin oneAcceptsOneLoops time space := by
  intro h
  obtain ⟨output, cost, final, ⟨fuel, hr⟩, _⟩ := h [] (fun _ => false)
  cases fuel with
  | zero => cases hr
  | succ fuel =>
    have hnone : execute (fun _ => false) (fuel + 1) oneAcceptsOneLoops
        (NTMState.init machine []) = none := by
      simp [oneAcceptsOneLoops, execute_choose_succ, NTMState.init, forever_runs_out]
    rw [hnone] at hr
    cases hr

end AlgoleanTests.SingleTapeNTM

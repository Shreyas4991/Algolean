/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Models.SingleTapeTM.Composition.Basic
public import Algolean.FuelExecMonad.Invariant
public import Algolean.UnitQuery

/-!
# Nondeterministic single-tape query programs

`NTMQuery` reuses the existing tape operations and adds a choice between two blocks. It has one
branch instruction and one loop instruction, whose bodies can contain choices. It cannot wrap
structured deterministic queries. Every query returns only unit;
tape contents and choices never become Lean return values.

A sequence of bits resolves the choices of one run. The interpreter can consume only its next
bit, through a choice instruction. Considering all sequences describes all computation branches.
Each choice costs one unit of time and no tape space. Other instructions retain their existing
costs. The choice sequence describes the run; it is not stored on the machine's physical tape.

Execution uses the existing `FuelExecMonad` interpreter and `ModelStateM`. Exhausting fuel returns
`none` for that sequence, so definitions requiring every branch to finish cannot discard a branch
that loops forever. Deterministic programs embed without consuming choice bits.
-/

@[expose] public section

namespace Algolean.Algorithms

open Cslib Cslib.Turing

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Single-tape queries with choices inside branches and loops. -/
inductive NTMQuery (tm : SingleTapeTM Symbol) : Type → Type where
  /-- Write using the existing deterministic tape operation. -/
  | write (symbol : Option Symbol) : NTMQuery tm Unit
  /-- Set the control label using the existing deterministic operation. -/
  | update (label : tm.State) : NTMQuery tm Unit
  /-- Move using the existing deterministic head and space accounting. -/
  | move (direction : Dir) : NTMQuery tm Unit
  /-- Select a block by testing the tape or control state. -/
  | branchCode (condition : TMCondition tm) (yes no : List (NTMQuery tm Unit)) : NTMQuery tm Unit
  /-- Repeat a block, testing its condition before each iteration. -/
  | whileCode (condition : TMCondition tm) (body : List (NTMQuery tm Unit)) : NTMQuery tm Unit
  /-- Continue with either of two blocks. -/
  | chooseCode (left right : List (NTMQuery tm Unit)) : NTMQuery tm Unit

/-- The physical machine state and the number of choices already made in this run. -/
@[ext]
structure NTMState (tm : SingleTapeTM Symbol) where
  /-- Tape, control state, head position, and tape-cell histories. -/
  machine : TMState tm
  /-- The next position to read from the externally supplied choice sequence. -/
  choiceIndex : ℕ := 0

/-- Initialize the physical tape before any choices have been made. -/
def NTMState.init (tm : SingleTapeTM Symbol) (input : List Symbol) : NTMState tm :=
  ⟨TMState.init tm input, 0⟩

namespace NTMQuery

variable {tm : SingleTapeTM Symbol}

/-- Neither deterministic instructions nor choices expose data to a Lean continuation. -/
theorem result_type (q : NTMQuery tm α) : α = Unit := by
  cases q <;> rfl

/-- Translate deterministic instructions and their bodies into the nondeterministic language. -/
def ofQuery : TMQuery tm α → NTMQuery tm α
  | .write symbol => .write symbol
  | .update label => .update label
  | .move direction => .move direction
  | .branchCode condition yes no =>
    .branchCode condition (yes.map ofQuery) (no.map ofQuery)
  | .whileCode condition body => .whileCode condition (body.map ofQuery)

/-- Lift a deterministic program without changing its instructions or their costs. -/
def ofDeterministic (program : Prog (TMQuery tm) α) : Prog (NTMQuery tm) α :=
  program.liftM (fun query => FreeM.lift (ofQuery query))

/-- Lifted deterministic programs still sequence through the existing free-monad operation. -/
@[simp] theorem ofDeterministic_bind (program : Prog (TMQuery tm) α)
    (next : α → Prog (TMQuery tm) β) :
    ofDeterministic (program >>= next) =
      (ofDeterministic program >>= fun a => ofDeterministic (next a)) := by
  simp [ofDeterministic]

/-- Lift an empty deterministic program. -/
@[simp] theorem ofDeterministic_pure (a : α) :
    ofDeterministic (pure a : Prog (TMQuery tm) α) = pure a := rfl

/-- A deterministic query remains one interpreter instruction after lifting. -/
@[simp] theorem ofDeterministic_lift (query : TMQuery tm α) :
    ofDeterministic (FreeM.lift query) = FreeM.lift (ofQuery query) := rfl

/-- Lifting a query and its continuation preserves the constructor form. -/
theorem ofDeterministic_liftBind (query : TMQuery tm α)
    (next : α → Prog (TMQuery tm) β) :
    ofDeterministic (.liftBind query next) =
      .liftBind (ofQuery query) (fun a => ofDeterministic (next a)) := rfl

/-- Translating a deterministic block translates each of its instructions once. -/
theorem ofDeterministic_assemble (code : List (TMQuery tm Unit))
    (next : Prog (TMQuery tm) α) :
    ofDeterministic (TMQuery.Internal.assemble code next) =
      UnitQuery.assemble (code.map ofQuery) (ofDeterministic next) := by
  induction code with
  | nil => rfl
  | cons query rest ih =>
    simp only [TMQuery.Internal.assemble, UnitQuery.assemble, ofDeterministic_liftBind,
      List.map_cons, ih]

/-- Select one fixed block based on a tape or state condition. -/
def branch (condition : TMCondition tm) (yes no : Prog (NTMQuery tm) Unit) :
    Prog (NTMQuery tm) Unit :=
  FreeM.lift (.branchCode condition (UnitQuery.instructions result_type yes)
    (UnitQuery.instructions result_type no))

/-- Repeat a fixed block that may itself contain choices. -/
def whileLoop (condition : TMCondition tm) (body : Prog (NTMQuery tm) Unit) :
    Prog (NTMQuery tm) Unit :=
  FreeM.lift (.whileCode condition (UnitQuery.instructions result_type body))

/-- Make a binary choice between fixed blocks; the choice is made inside the model. -/
def choose (left right : Prog (NTMQuery tm) Unit) : Prog (NTMQuery tm) Unit :=
  FreeM.lift (.chooseCode (UnitQuery.instructions result_type left)
    (UnitQuery.instructions result_type right))

variable [DecidableEq Symbol] [DecidableEq tm.State]

/-- Reuse a primitive deterministic instruction's physical state change and resource charge. -/
def primitiveStep (query : TMQuery tm Unit) (next : Unit → Prog (NTMQuery tm) β)
    (s : NTMState tm) : FuelExecMonad.Step (NTMQuery tm) (NTMState tm) TMCost β :=
  let pending := TMQuery.step query pure s.machine
  ⟨pending.cost, {s with machine := pending.machine}, next ()⟩

/-- Execute one query using the next choice bit only when a choice instruction is reached. -/
def step (choices : ℕ → Bool) (q : NTMQuery tm α) (next : α → Prog (NTMQuery tm) β)
    (s : NTMState tm) : FuelExecMonad.Step (NTMQuery tm) (NTMState tm) TMCost β :=
  match q with
  | .write symbol => primitiveStep (.write symbol) next s
  | .update label => primitiveStep (.update label) next s
  | .move direction => primitiveStep (.move direction) next s
  | .branchCode condition yes no =>
    ⟨0, s, UnitQuery.assemble (if condition.eval s.machine.config then yes else no) (next ())⟩
  | .whileCode condition body =>
    ⟨0, s, if condition.eval s.machine.config then
      UnitQuery.assemble body (FreeM.lift (.whileCode condition body) >>= next)
    else next ()⟩
  | .chooseCode left right =>
    ⟨⟨1, 0⟩, {s with choiceIndex := s.choiceIndex + 1},
      UnitQuery.assemble (if choices s.choiceIndex then left else right) (next ())⟩

/-- Supply the nondeterministic query language to the shared fuel interpreter. -/
def interpreter (choices : ℕ → Bool) :
    FuelExecMonad.Interpreter (NTMQuery tm) (NTMState tm) TMCost where
  step := step choices
  step_bind := by
    intro α β γ query next cont s
    cases query <;> simp [step, primitiveStep, UnitQuery.assemble_bind]
    split <;> simp [UnitQuery.assemble_bind, bind_assoc]

/-- Joint state and cost interpretation for one sequence of branch choices. -/
abbrev model (choices : ℕ → Bool) :
    ModelStateM (NTMQuery tm) (FuelExecMonad (NTMState tm)) TMCost :=
  (interpreter choices).toModel

/-- Run one branch with an external fuel budget. Other branches use other choice sequences. -/
abbrev execute (choices : ℕ → Bool) (fuel : ℕ) (program : Prog (NTMQuery tm) α)
    (s : NTMState tm) : Option (AddWriter TMCost α × FuelExecState (NTMState tm)) :=
  FuelExecMonad.execute (model choices) fuel program s

/-- A choice consumes its next bit, costs one unit of time, and runs only the selected block. -/
@[simp] theorem execute_choose_succ (choices : ℕ → Bool) (fuel : ℕ)
    (left right : Prog (NTMQuery tm) Unit) (s : NTMState tm) :
    execute choices (fuel + 1) (choose left right) s = (do
      let (result, final) ← execute choices fuel
        (if choices s.choiceIndex then left else right) {s with choiceIndex := s.choiceIndex + 1}
      pure (⟨result.ret, ⟨1, 0⟩ + result.tell⟩, final)) := by
  change FuelExecMonad.execute (interpreter choices).toModel (fuel + 1)
    (.liftBind (.chooseCode (UnitQuery.instructions result_type left)
      (UnitQuery.instructions result_type right)) pure) s = _
  rw [FuelExecMonad.execute_liftBind_succ]
  simp only [interpreter, step]
  split <;> simp only [UnitQuery.assemble_instructions] <;> rfl

/-- A tape or state test selects a block without consuming a choice bit. -/
@[simp] theorem execute_branch_succ (choices : ℕ → Bool) (fuel : ℕ)
    (condition : TMCondition tm) (yes no : Prog (NTMQuery tm) Unit) (s : NTMState tm) :
    execute choices (fuel + 1) (branch condition yes no) s =
      if condition.eval s.machine.config then execute choices fuel yes s
      else execute choices fuel no s := by
  change FuelExecMonad.execute (interpreter choices).toModel (fuel + 1)
    (.liftBind (.branchCode condition (UnitQuery.instructions result_type yes)
      (UnitQuery.instructions result_type no)) pure) s = _
  rw [FuelExecMonad.execute_liftBind_succ]
  simp only [interpreter, step]
  split <;> simp only [UnitQuery.assemble_instructions, zero_add]
  all_goals
    change (execute choices fuel _ s).bind some = _
    simp

/-- Each loop test consumes fuel; choices inside its body are resolved as they are reached. -/
theorem execute_while_succ (choices : ℕ → Bool) (fuel : ℕ) (condition : TMCondition tm)
    (body : Prog (NTMQuery tm) Unit) (s : NTMState tm) :
    execute choices (fuel + 1) (whileLoop condition body) s =
      if condition.eval s.machine.config then
        execute choices fuel (do body; whileLoop condition body) s
      else some (⟨(), 0⟩, ⟨s, fuel⟩) := by
  change FuelExecMonad.execute (interpreter choices).toModel (fuel + 1)
    (.liftBind (.whileCode condition (UnitQuery.instructions result_type body)) pure) s = _
  rw [FuelExecMonad.execute_liftBind_succ]
  simp only [interpreter, step, UnitQuery.assemble_instructions_seq]
  split
  · simp only [bind_pure, zero_add]
    change (execute choices fuel (do body; whileLoop condition body) s).bind some = _
    simp
  · simp

/-- A particular sequence of choices finishes with the stated cost and state. -/
def Completes (choices : ℕ → Bool) (program : Prog (NTMQuery tm) Unit) (s : NTMState tm)
    (cost : TMCost) (final : NTMState tm) : Prop :=
  ∃ fuel, execute choices fuel program s = some (⟨(), cost⟩, ⟨final, 0⟩)

/-- Lifting a deterministic instruction preserves its next state, cost, and remaining code. -/
theorem step_ofDeterministic (choices : ℕ → Bool) (query : TMQuery tm α)
    (next : α → Prog (TMQuery tm) β) (s : NTMState tm) :
    step choices (ofQuery query) (fun a => ofDeterministic (next a)) s =
      let pending := TMQuery.step query next s.machine
      ⟨pending.cost, {s with machine := pending.machine}, ofDeterministic pending.program⟩ := by
  cases query with
  | write symbol => simp only [ofQuery, step, primitiveStep, TMQuery.step]
  | update label => simp only [ofQuery, step, primitiveStep, TMQuery.step]
  | move direction => cases direction <;> simp only [ofQuery, step, primitiveStep, TMQuery.step]
  | branchCode condition yes no =>
    simp only [ofQuery, step, TMQuery.step]
    split <;> simp only [ofDeterministic_assemble]
  | whileCode condition body =>
    simp only [ofQuery, step, TMQuery.step]
    split
    · rw [ofDeterministic_assemble, ofDeterministic_bind]
      simp only [ofDeterministic, FreeM.liftM_lift, ofQuery]
    · rfl

/-- A lifted deterministic program ignores the choice sequence and preserves fuel and costs. -/
theorem execute_ofDeterministic (choices : ℕ → Bool) (fuel : ℕ)
    (program : Prog (TMQuery tm) α) (s : TMState tm) (index : ℕ) :
    execute choices fuel (ofDeterministic program) ⟨s, index⟩ =
      (TMQuery.execute fuel program s).map (fun (result, final) =>
        (result, ⟨⟨final.machine, index⟩, final.fuel⟩)) := by
  induction fuel generalizing program s with
  | zero =>
    cases program with
    | pure a => rfl
    | liftBind query next =>
      simp only [ofDeterministic_liftBind, execute, FuelExecMonad.execute_zero_liftBind,
        TMQuery.execute, Option.map_none]
  | succ fuel ih =>
    cases program with
    | pure a => rfl
    | liftBind query next =>
      simp only [ofDeterministic_liftBind, execute, FuelExecMonad.execute_liftBind_succ,
        interpreter, step_ofDeterministic]
      have hrun := ih (TMQuery.step query next s).program (TMQuery.step query next s).machine
      dsimp only [execute, model, interpreter] at hrun
      rw [hrun]
      change ((TMQuery.execute fuel (TMQuery.step query next s).program
        (TMQuery.step query next s).machine).map _).bind _ =
        ((TMQuery.execute fuel (TMQuery.step query next s).program
          (TMQuery.step query next s).machine).bind _).map _
      cases TMQuery.execute fuel (TMQuery.step query next s).program
        (TMQuery.step query next s).machine <;> rfl

/-- A lifted deterministic program has exactly the original completed runs. -/
theorem completes_ofDeterministic_iff (choices : ℕ → Bool) (program : Prog (TMQuery tm) Unit)
    (s : TMState tm) (index : ℕ) (cost : TMCost) (final : NTMState tm) :
    Completes choices (ofDeterministic program) ⟨s, index⟩ cost final ↔
      TMQuery.Completes program s cost final.machine ∧ final.choiceIndex = index := by
  constructor
  · rintro ⟨fuel, h⟩
    rw [execute_ofDeterministic] at h
    cases hr : TMQuery.execute fuel program s with
    | none => simp [hr] at h
    | some pair =>
      obtain ⟨result, state⟩ := pair
      simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, hstate⟩ := h
      have hs : state = ⟨final.machine, 0⟩ := by
        apply FuelExecState.ext
        · exact congrArg (fun t => t.machine.machine) hstate
        · exact congrArg (fun t : FuelExecState (NTMState tm) => t.fuel) hstate
      refine ⟨⟨fuel, ?_⟩, ?_⟩
      · simpa only [hs] using hr
      · exact (congrArg (fun t => t.machine.choiceIndex) hstate).symm
  · rintro ⟨⟨fuel, h⟩, hindex⟩
    refine ⟨fuel, ?_⟩
    rw [execute_ofDeterministic, h]
    cases final
    simp_all

/-- A step charges exactly the cells added to the physical tape's history. -/
theorem step_cellsAllocated (choices : ℕ → Bool) (query : NTMQuery tm α)
    (next : α → Prog (NTMQuery tm) β) (s : NTMState tm) :
    s.machine.cellsAllocated.card + (step choices query next s).cost.cellsAllocated =
      (step choices query next s).machine.machine.cellsAllocated.card := by
  cases query with
  | write symbol => exact TMQuery.step_cellsAllocated (.write symbol) pure s.machine
  | update label => exact TMQuery.step_cellsAllocated (.update label) pure s.machine
  | move direction => exact TMQuery.step_cellsAllocated (.move direction) pure s.machine
  | branchCode condition yes no => simp [step]
  | whileCode condition body => simp [step]
  | chooseCode left right => simp [step]

/-- Every step adds at most as many cells as it charges units of time. -/
theorem step_cellsAllocated_le_steps (choices : ℕ → Bool) (query : NTMQuery tm α)
    (next : α → Prog (NTMQuery tm) β) (s : NTMState tm) :
    (step choices query next s).cost.cellsAllocated ≤ (step choices query next s).cost.steps := by
  cases query with
  | write symbol => exact TMQuery.step_cellsAllocated_le_steps (.write symbol) pure s.machine
  | update label => exact TMQuery.step_cellsAllocated_le_steps (.update label) pure s.machine
  | move direction => exact TMQuery.step_cellsAllocated_le_steps (.move direction) pure s.machine
  | branchCode condition yes no => simp [step]
  | whileCode condition body => simp [step]
  | chooseCode left right => simp [step]

/-- Total space retains the initial cells and every subsequently reached cell. -/
theorem Completes.space_eq {choices : ℕ → Bool} {program : Prog (NTMQuery tm) Unit}
    {s final : NTMState tm} {cost : TMCost} (h : Completes choices program s cost final) :
    final.machine.spaceUsed = s.machine.spaceUsed + cost.cellsAllocated := by
  obtain ⟨fuel, h⟩ := h
  exact (FuelExecMonad.execute_invariant
    (fun s cost t => s.machine.spaceUsed + cost.cellsAllocated = t.machine.spaceUsed)
    (by intro s; simp)
    (by intro s t u a b ha hb; simp only [TMCost.add_cellsAllocated]; omega)
    (fun q next s => step_cellsAllocated choices q next s) h).symm

/-- Time bounds the extra cells used on each completed branch. -/
theorem Completes.space_le_time {choices : ℕ → Bool} {program : Prog (NTMQuery tm) Unit}
    {s final : NTMState tm} {cost : TMCost} (h : Completes choices program s cost final) :
    cost.cellsAllocated ≤ cost.steps := by
  obtain ⟨fuel, h⟩ := h
  exact FuelExecMonad.execute_invariant
    (fun _ cost _ => cost.cellsAllocated ≤ cost.steps)
    (by intro s; simp)
    (by intro s t u a b ha hb; exact Nat.add_le_add ha hb)
    (fun q next s => step_cellsAllocated_le_steps choices q next s) h

end NTMQuery
end Algolean.Algorithms

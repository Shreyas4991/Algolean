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
# Deterministic verification with a one-way certificate stream

A certificate supplies a deterministic verifier with bits that explain an accepting computation.
The verifier reads each bit once, in order. This follows the certificate access used by
[Arora and Barak, *Computational Complexity: A Modern Approach*, web draft, Section 4.4.1,
Definition 4.17](https://theory.cs.princeton.edu/complexity/spacechap.pdf#page=14).
Each read here costs one time unit. Certificate storage and its head position are excluded from
space. We retain Algolean's total-space convention for the physical tape, including the input;
the cited definition instead counts working space with a separate read-only input tape.

Putting the certificate beside the input, as our existing `NP` definition does, is convenient
for polynomial-time verification. Counting that whole certificate as tape space would also
restrict its length. A separate stream lets a verifier check a long certificate with little
memory. Allowing the verifier to revisit old certificate bits would provide different access:
a nondeterministic machine would need to remember earlier choices to reproduce those reads.

Streams have type `ℕ → Bool`, but a completed check reads only a finite prefix. The program can
neither inspect the stream through Lean nor read the certificate head position. A bound on time
also bounds how many bits it reads. Every certificate must be checked within the stated bounds;
only acceptance requires the existence of a suitable certificate. Requiring a bound only on
accepting runs is another formulation, whose comparison would need a clock construction.
-/

@[expose] public section

namespace Algolean.Algorithms

open Cslib Cslib.Turing

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Deterministic single-tape queries with one-way certificate reads inside branches and loops. -/
inductive CertificateQuery (tm : SingleTapeTM Symbol) : Type → Type where
  /-- Write using the existing deterministic tape operation. -/
  | write (symbol : Option Symbol) : CertificateQuery tm Unit
  /-- Set the control label using the existing deterministic operation. -/
  | update (label : tm.State) : CertificateQuery tm Unit
  /-- Move using the existing deterministic head and space accounting. -/
  | move (direction : Dir) : CertificateQuery tm Unit
  /-- Select a block by testing the tape or control state. -/
  | branchCode (condition : TMCondition tm) (yes no : List (CertificateQuery tm Unit)) :
      CertificateQuery tm Unit
  /-- Repeat a block, testing its condition before each iteration. -/
  | whileCode (condition : TMCondition tm) (body : List (CertificateQuery tm Unit)) :
      CertificateQuery tm Unit
  /-- Consume the next certificate bit and execute the corresponding block. -/
  | readCode (left right : List (CertificateQuery tm Unit)) : CertificateQuery tm Unit

/-- The physical machine state and the position on the external certificate stream. -/
@[ext]
structure CertificateState (tm : SingleTapeTM Symbol) where
  /-- Tape, control state, head position, and tape-cell histories. -/
  machine : TMState tm
  /-- The next position to read from the external certificate stream. -/
  certificateIndex : ℕ := 0

/-- Initialize the physical tape and place the certificate head at its first bit. -/
def CertificateState.init (tm : SingleTapeTM Symbol) (input : List Symbol) : CertificateState tm :=
  ⟨TMState.init tm input, 0⟩

namespace CertificateQuery

variable {tm : SingleTapeTM Symbol}

/-- Neither tape instructions nor certificate reads expose data to a Lean continuation. -/
theorem result_type (q : CertificateQuery tm α) : α = Unit := by
  cases q <;> rfl

/-- Translate ordinary tape instructions into the certificate-verifier language. -/
def ofQuery : TMQuery tm α → CertificateQuery tm α
  | .write symbol => .write symbol
  | .update label => .update label
  | .move direction => .move direction
  | .branchCode condition yes no =>
    .branchCode condition (yes.map ofQuery) (no.map ofQuery)
  | .whileCode condition body => .whileCode condition (body.map ofQuery)

/-- Lift a deterministic program without changing its instructions or their costs. -/
def ofDeterministic (program : Prog (TMQuery tm) α) : Prog (CertificateQuery tm) α :=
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
def branch (condition : TMCondition tm) (yes no : Prog (CertificateQuery tm) Unit) :
    Prog (CertificateQuery tm) Unit :=
  FreeM.lift (.branchCode condition (UnitQuery.instructions result_type yes)
    (UnitQuery.instructions result_type no))

/-- Repeat a fixed block that may itself read the certificate. -/
def whileLoop (condition : TMCondition tm) (body : Prog (CertificateQuery tm) Unit) :
    Prog (CertificateQuery tm) Unit :=
  FreeM.lift (.whileCode condition (UnitQuery.instructions result_type body))

/-- Read the next certificate bit and select its fixed block inside the model. -/
def readCertificate (left right : Prog (CertificateQuery tm) Unit) :
    Prog (CertificateQuery tm) Unit :=
  FreeM.lift (.readCode (UnitQuery.instructions result_type left)
    (UnitQuery.instructions result_type right))

variable [DecidableEq Symbol] [DecidableEq tm.State]

/-- Reuse a primitive deterministic instruction's physical state change and resource charge. -/
def primitiveStep (query : TMQuery tm Unit) (next : Unit → Prog (CertificateQuery tm) β)
    (s : CertificateState tm) :
    FuelExecMonad.Step (CertificateQuery tm) (CertificateState tm) TMCost β :=
  let pending := TMQuery.step query pure s.machine
  ⟨pending.cost, {s with machine := pending.machine}, next ()⟩

/-- Execute one query, consuming a bit only at a certificate-read instruction. -/
def step (certificate : ℕ → Bool) (q : CertificateQuery tm α)
    (next : α → Prog (CertificateQuery tm) β)
    (s : CertificateState tm) :
    FuelExecMonad.Step (CertificateQuery tm) (CertificateState tm) TMCost β :=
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
  | .readCode left right =>
    ⟨⟨1, 0⟩, {s with certificateIndex := s.certificateIndex + 1},
      UnitQuery.assemble (if certificate s.certificateIndex then left else right) (next ())⟩

/-- Supply the deterministic certificate-verifier language to the shared fuel interpreter. -/
def interpreter (certificate : ℕ → Bool) :
    FuelExecMonad.Interpreter (CertificateQuery tm) (CertificateState tm) TMCost where
  step := step certificate
  step_bind := by
    intro α β γ query next cont s
    cases query <;> simp [step, primitiveStep, UnitQuery.assemble_bind]
    split <;> simp [UnitQuery.assemble_bind, bind_assoc]

/-- Joint state and cost interpretation for one supplied certificate stream. -/
abbrev model (certificate : ℕ → Bool) :
    ModelStateM (CertificateQuery tm) (FuelExecMonad (CertificateState tm)) TMCost :=
  (interpreter certificate).toModel

/-- Run the deterministic verifier on a supplied certificate with an external fuel budget. -/
abbrev execute (certificate : ℕ → Bool) (fuel : ℕ) (program : Prog (CertificateQuery tm) α)
    (s : CertificateState tm) : Option (AddWriter TMCost α × FuelExecState (CertificateState tm)) :=
  FuelExecMonad.execute (model certificate) fuel program s

/-- A certificate read consumes one bit, costs one time unit, and runs the selected block. -/
@[simp] theorem execute_readCertificate_succ (certificate : ℕ → Bool) (fuel : ℕ)
    (left right : Prog (CertificateQuery tm) Unit) (s : CertificateState tm) :
    execute certificate (fuel + 1) (readCertificate left right) s = (do
      let (result, final) ← execute certificate fuel
        (if certificate s.certificateIndex then left else right)
        {s with certificateIndex := s.certificateIndex + 1}
      pure (⟨result.ret, ⟨1, 0⟩ + result.tell⟩, final)) := by
  change FuelExecMonad.execute (interpreter certificate).toModel (fuel + 1)
    (.liftBind (.readCode (UnitQuery.instructions result_type left)
      (UnitQuery.instructions result_type right)) pure) s = _
  rw [FuelExecMonad.execute_liftBind_succ]
  simp only [interpreter, step]
  split <;> simp only [UnitQuery.assemble_instructions] <;> rfl

/-- A tape or state test selects a block without consuming a certificate bit. -/
@[simp] theorem execute_branch_succ (certificate : ℕ → Bool) (fuel : ℕ)
    (condition : TMCondition tm) (yes no : Prog (CertificateQuery tm) Unit)
    (s : CertificateState tm) :
    execute certificate (fuel + 1) (branch condition yes no) s =
      if condition.eval s.machine.config then execute certificate fuel yes s
      else execute certificate fuel no s := by
  change FuelExecMonad.execute (interpreter certificate).toModel (fuel + 1)
    (.liftBind (.branchCode condition (UnitQuery.instructions result_type yes)
      (UnitQuery.instructions result_type no)) pure) s = _
  rw [FuelExecMonad.execute_liftBind_succ]
  simp only [interpreter, step]
  split <;> simp only [UnitQuery.assemble_instructions, zero_add]
  all_goals
    change (execute certificate fuel _ s).bind some = _
    simp

/-- Each loop test consumes fuel; certificate reads occur as its body executes. -/
theorem execute_while_succ (certificate : ℕ → Bool) (fuel : ℕ) (condition : TMCondition tm)
    (body : Prog (CertificateQuery tm) Unit) (s : CertificateState tm) :
    execute certificate (fuel + 1) (whileLoop condition body) s =
      if condition.eval s.machine.config then
        execute certificate fuel (do body; whileLoop condition body) s
      else some (⟨(), 0⟩, ⟨s, fuel⟩) := by
  change FuelExecMonad.execute (interpreter certificate).toModel (fuel + 1)
    (.liftBind (.whileCode condition (UnitQuery.instructions result_type body)) pure) s = _
  rw [FuelExecMonad.execute_liftBind_succ]
  simp only [interpreter, step, UnitQuery.assemble_instructions_seq]
  split
  · simp only [bind_pure, zero_add]
    change (execute certificate fuel (do body; whileLoop condition body) s).bind some = _
    simp
  · simp

/-- The supplied certificate leads to completion with the stated cost and state. -/
def Completes (certificate : ℕ → Bool) (program : Prog (CertificateQuery tm) Unit)
    (s : CertificateState tm)
    (cost : TMCost) (final : CertificateState tm) : Prop :=
  ∃ fuel, execute certificate fuel program s = some (⟨(), cost⟩, ⟨final, 0⟩)

/-- Lifting a deterministic instruction preserves its next state, cost, and remaining code. -/
theorem step_ofDeterministic (certificate : ℕ → Bool) (query : TMQuery tm α)
    (next : α → Prog (TMQuery tm) β) (s : CertificateState tm) :
    step certificate (ofQuery query) (fun a => ofDeterministic (next a)) s =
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

/-- A lifted deterministic program ignores the certificate stream and preserves fuel and costs. -/
theorem execute_ofDeterministic (certificate : ℕ → Bool) (fuel : ℕ)
    (program : Prog (TMQuery tm) α) (s : TMState tm) (index : ℕ) :
    execute certificate fuel (ofDeterministic program) ⟨s, index⟩ =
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
theorem completes_ofDeterministic_iff (certificate : ℕ → Bool) (program : Prog (TMQuery tm) Unit)
    (s : TMState tm) (index : ℕ) (cost : TMCost) (final : CertificateState tm) :
    Completes certificate (ofDeterministic program) ⟨s, index⟩ cost final ↔
      TMQuery.Completes program s cost final.machine ∧ final.certificateIndex = index := by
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
        · exact congrArg (fun t : FuelExecState (CertificateState tm) => t.fuel) hstate
      refine ⟨⟨fuel, ?_⟩, ?_⟩
      · simpa only [hs] using hr
      · exact (congrArg (fun t => t.machine.certificateIndex) hstate).symm
  · rintro ⟨⟨fuel, h⟩, hindex⟩
    refine ⟨fuel, ?_⟩
    rw [execute_ofDeterministic, h]
    cases final
    simp_all

/-- A step charges exactly the cells added to the physical tape's history. -/
theorem step_cellsAllocated (certificate : ℕ → Bool) (query : CertificateQuery tm α)
    (next : α → Prog (CertificateQuery tm) β) (s : CertificateState tm) :
    s.machine.cellsAllocated.card + (step certificate query next s).cost.cellsAllocated =
      (step certificate query next s).machine.machine.cellsAllocated.card := by
  cases query with
  | write symbol => exact TMQuery.step_cellsAllocated (.write symbol) pure s.machine
  | update label => exact TMQuery.step_cellsAllocated (.update label) pure s.machine
  | move direction => exact TMQuery.step_cellsAllocated (.move direction) pure s.machine
  | branchCode condition yes no => simp [step]
  | whileCode condition body => simp [step]
  | readCode left right => simp [step]

/-- Every step adds at most as many cells as it charges units of time. -/
theorem step_cellsAllocated_le_steps (certificate : ℕ → Bool) (query : CertificateQuery tm α)
    (next : α → Prog (CertificateQuery tm) β) (s : CertificateState tm) :
    (step certificate query next s).cost.cellsAllocated ≤
      (step certificate query next s).cost.steps := by
  cases query with
  | write symbol => exact TMQuery.step_cellsAllocated_le_steps (.write symbol) pure s.machine
  | update label => exact TMQuery.step_cellsAllocated_le_steps (.update label) pure s.machine
  | move direction => exact TMQuery.step_cellsAllocated_le_steps (.move direction) pure s.machine
  | branchCode condition yes no => simp [step]
  | whileCode condition body => simp [step]
  | readCode left right => simp [step]

/-- Total space retains the initial cells and every subsequently reached cell. -/
theorem Completes.space_eq {certificate : ℕ → Bool} {program : Prog (CertificateQuery tm) Unit}
    {s final : CertificateState tm} {cost : TMCost}
    (h : Completes certificate program s cost final) :
    final.machine.spaceUsed = s.machine.spaceUsed + cost.cellsAllocated := by
  obtain ⟨fuel, h⟩ := h
  exact (FuelExecMonad.execute_invariant
    (fun s cost t => s.machine.spaceUsed + cost.cellsAllocated = t.machine.spaceUsed)
    (by intro s; simp)
    (by intro s t u a b ha hb; simp only [TMCost.add_cellsAllocated]; omega)
    (fun q next s => step_cellsAllocated certificate q next s) h).symm

/-- Time bounds the extra physical cells used by a completed verification. -/
theorem Completes.space_le_time {certificate : ℕ → Bool} {program : Prog (CertificateQuery tm) Unit}
    {s final : CertificateState tm} {cost : TMCost}
    (h : Completes certificate program s cost final) :
    cost.cellsAllocated ≤ cost.steps := by
  obtain ⟨fuel, h⟩ := h
  exact FuelExecMonad.execute_invariant
    (fun _ cost _ => cost.cellsAllocated ≤ cost.steps)
    (by intro s; simp)
    (by intro s t u a b ha hb; exact Nat.add_le_add ha hb)
    (fun q next s => step_cellsAllocated_le_steps certificate q next s) h

/-- The number of certificate bits consumed by a completed check is bounded by its time cost. -/
theorem Completes.certificateReads_le_time {certificate : ℕ → Bool}
    {program : Prog (CertificateQuery tm) Unit} {s final : CertificateState tm} {cost : TMCost}
    (h : Completes certificate program s cost final) :
    final.certificateIndex ≤ s.certificateIndex + cost.steps := by
  obtain ⟨fuel, hr⟩ := h
  exact FuelExecMonad.execute_invariant
    (fun s cost t => t.certificateIndex ≤ s.certificateIndex + cost.steps)
    (by intro s; simp)
    (by intro s t u a b ha hb; simp only [TMCost.add_steps]; omega)
    (by intro α β query next s; cases query <;> simp [interpreter, step, primitiveStep]) hr

private theorem step_certificateIndex (certificate : ℕ → Bool) (query : CertificateQuery tm α)
    (next : α → Prog (CertificateQuery tm) β) (s : CertificateState tm) :
    s.certificateIndex ≤ (step certificate query next s).machine.certificateIndex ∧
      (step certificate query next s).machine.certificateIndex ≤ s.certificateIndex + 1 := by
  cases query <;> simp [step, primitiveStep]

private theorem step_congr_certificate {certificate other : ℕ → Bool}
    (query : CertificateQuery tm α) (next : α → Prog (CertificateQuery tm) β)
    (s : CertificateState tm) (h : certificate s.certificateIndex = other s.certificateIndex) :
    step certificate query next s = step other query next s := by
  cases query <;> simp only [step, h]

private theorem run_congr_prefix (certificate other : ℕ → Bool) (fuel : ℕ)
    (program : Prog (CertificateQuery tm) α) (s : CertificateState tm)
    (h : ∀ i, s.certificateIndex ≤ i → i < s.certificateIndex + fuel →
      certificate i = other i) :
    (interpreter certificate).run fuel program s = (interpreter other).run fuel program s := by
  induction fuel generalizing program s with
  | zero => cases program <;> rfl
  | succ fuel ih =>
    cases program with
    | pure a => rfl
    | liftBind query next =>
      have heq := step_congr_certificate query next s
        (h s.certificateIndex (by omega) (by omega))
      have hi := step_certificateIndex other query next s
      have hr := ih (step other query next s).program (step other query next s).machine (by
        intro i hlo hhi
        exact h i (by omega) (by omega))
      simp only [FuelExecMonad.Interpreter.run, interpreter, heq]
      exact congrArg (fun run : Option (AddWriter TMCost α × FuelExecState (CertificateState tm)) =>
        run.bind (fun (result, final) =>
          some ((⟨result.ret, (step other query next s).cost + result.tell⟩ : AddWriter TMCost α),
            final))) hr

/-- Execution with a fixed fuel budget can inspect only a finite prefix of the certificate. -/
theorem execute_congr_prefix (certificate other : ℕ → Bool) (fuel : ℕ)
    (program : Prog (CertificateQuery tm) α) (s : CertificateState tm)
    (h : ∀ i, s.certificateIndex ≤ i → i < s.certificateIndex + fuel →
      certificate i = other i) :
    execute certificate fuel program s = execute other fuel program s := by
  simp only [execute, FuelExecMonad.execute_eq_run]
  exact run_congr_prefix certificate other fuel program s h

/-- Each completed check has a finite certificate giving the same output, costs, and final state. -/
theorem Completes.finite_certificate {certificate : ℕ → Bool}
    {program : Prog (CertificateQuery tm) Unit} {s final : CertificateState tm} {cost : TMCost}
    (h : Completes certificate program s cost final) :
    ∃ word : List Bool,
      Completes (fun i => word[i]?.getD false) program s cost final := by
  obtain ⟨fuel, hr⟩ := h
  refine ⟨List.ofFn (fun i : Fin (s.certificateIndex + fuel) => certificate i), fuel, ?_⟩
  rw [← execute_congr_prefix certificate _ fuel program s]
  · exact hr
  · intro i _ hi
    simp [hi]

end CertificateQuery
end Algolean.Algorithms

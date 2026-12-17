/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.FuelExecMonad.Invariant
public import Algolean.Models.WordRAM
public import Algolean.UnitQuery

/-!
# Nondeterministic Word-RAM queries

`NWordRAM w k` extends the instruction set of `WordRAM w k` with `guess dst`, which writes
an arbitrary `w`-bit word into register `dst`. Like every other instruction, it returns
`Unit`. Programs can use a guessed word through ordinary register operations, including
comparisons that control branches and loops.

A sequence of words resolves the guesses along one execution path. Only a guess advances
the index into this sequence. `execute_of_eqOn` shows that changing the sequence outside the
consumed range preserves a successful run. The sequence and its index are external to RAM.
Each guess costs one time unit and accesses no memory cells. All other instructions retain
their WordRAM costs. Each instruction, including each flag test, consumes one unit of
interpreter fuel. Exhausting fuel returns `none`.

`ofDeterministic` embeds a `WordRAM` program at any point in a path.
`execute_ofDeterministic` preserves its exact execution and leaves the next choice untouched.

The whole-word guess follows the bounded RAM computation in
[Arithmetic tensor geometry, §9](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).
This module describes individual paths and leaves acceptance and path weights to the caller.
-/

@[expose] public section

namespace Algolean.Algorithms

open Cslib
open WordRAM (Word Register UnOp BinOp CmpOp RAMState RAMCost)

/-- Word-RAM instructions with whole-word guesses allowed inside branches and loops. -/
inductive NWordRAM (w k : Nat) : Type → Type where
  | nop : NWordRAM w k Unit
  | set (dst : Register k) (value : Word w) : NWordRAM w k Unit
  | copy (dst src : Register k) : NWordRAM w k Unit
  | load (dst addr : Register k) : NWordRAM w k Unit
  | store (addr src : Register k) : NWordRAM w k Unit
  | unop (op : UnOp) (dst : Register k) : NWordRAM w k Unit
  | binop (op : BinOp) (dst x y : Register k) : NWordRAM w k Unit
  | bnot (dst src : Register k) : NWordRAM w k Unit
  | cmp (op : CmpOp) (x y : Register k) : NWordRAM w k Unit
  | clearFlag (op : CmpOp) : NWordRAM w k Unit
  /-- Write the next nondeterministically chosen word to a register. -/
  | guess (dst : Register k) : NWordRAM w k Unit
  | branchCode (op : CmpOp) (yes no : List (NWordRAM w k Unit)) : NWordRAM w k Unit
  | whileCode (op : CmpOp) (body : List (NWordRAM w k Unit)) : NWordRAM w k Unit

/-- The physical machine and the number of words guessed so far. -/
@[ext]
structure NRAMState (w k : Nat) where
  /-- Memory, registers, and comparison flags. -/
  machine : RAMState w k
  /-- Index of the next word in the externally supplied choice sequence. -/
  choiceIndex : Nat := 0

/-- Start a path from a supplied WordRAM state before making any guesses. -/
@[simps] def NRAMState.init (machine : RAMState w k) : NRAMState w k := ⟨machine, 0⟩

/-- Start with zero memory and registers and all flags cleared. -/
abbrev NRAMState.zero : NRAMState w k := init RAMState.zero

namespace NWordRAM

variable {w k : Nat}

/-- Machine data and nondeterministic choices cannot pass to Lean through query results. -/
theorem result_type (q : NWordRAM w k α) : α = Unit := by
  cases q <;> rfl

/-- Select a block using an existing comparison flag. -/
def branch (op : CmpOp) (yes no : Prog (NWordRAM w k) Unit) : Prog (NWordRAM w k) Unit := do
  NWordRAM.branchCode op (UnitQuery.instructions result_type yes)
    <| UnitQuery.instructions result_type no

/-- Test a flag without performing a new comparison. -/
def flag (op : CmpOp) : Prog.Condition (NWordRAM w k) := branch op

/-- Compare two registers each time the condition is tested. -/
def test (op : CmpOp) (x y : Register k) : Prog.Condition (NWordRAM w k) := fun yes no => do
  cmp (w := w) op x y
  branch op yes no

@[simp, grind =] theorem ifThenElse_flag (op : CmpOp) (yes no : Prog (NWordRAM w k) Unit) :
    Prog.ifThenElse (flag op) yes no = branch op yes no := rfl

@[simp, grind =] theorem ifThenElse_test (op : CmpOp) (x y : Register k)
    (yes no : Prog (NWordRAM w k) Unit) :
    Prog.ifThenElse (test op x y) yes no = (do cmp (w := w) op x y; branch op yes no) := rfl

/-- Repeat a block while the designated flag is true. -/
def whileLoop (op : CmpOp) (body : Prog (NWordRAM w k) Unit) : Prog (NWordRAM w k) Unit := do
  NWordRAM.whileCode op
    <| UnitQuery.instructions result_type body

/-- Recompute the comparison before each iteration and on exit. -/
def whileCompare (op : CmpOp) (x y : Register k) (body : Prog (NWordRAM w k) Unit) :
    Prog (NWordRAM w k) Unit := do
  cmp (w := w) op x y
  whileLoop op (do body; cmp (w := w) op x y)

variable (choices : Nat → Word w)

/-- Execute one instruction. Only a guess reads a choice word and advances the index. -/
@[simp, grind]
def step (q : NWordRAM w k α) (next : α → Prog (NWordRAM w k) β)
    (s : NRAMState w k) : FuelExecMonad.Step (NWordRAM w k) (NRAMState w k) (RAMCost w) β :=
  -- Use the deterministic step only for instructions with no pending code.
  let primitive (op : WordRAM w k Unit) (resume : Unit → Prog (NWordRAM w k) β)
      (index : Nat := s.choiceIndex) :=
    let pending := WordRAM.step op pure s.machine
    FuelExecMonad.Step.mk pending.cost (NRAMState.mk pending.machine index) (resume ())
  match q with
  | .nop => primitive .nop next
  | .set dst value => primitive (.set dst value) next
  | .copy dst src => primitive (.copy dst src) next
  | .load dst addr => primitive (.load dst addr) next
  | .store addr src => primitive (.store addr src) next
  | .unop op dst => primitive (.unop op dst) next
  | .binop op dst x y => primitive (.binop op dst x y) next
  | .bnot dst src => primitive (.bnot dst src) next
  | .cmp op x y => primitive (.cmp op x y) next
  | .clearFlag op => primitive (.clearFlag op) next
  | .guess dst => primitive (.set dst (choices s.choiceIndex)) next (s.choiceIndex + 1)
  | .branchCode op yes no =>
    ⟨0, s, UnitQuery.assemble (if s.machine.Flags op then yes else no) (next ())⟩
  | .whileCode op body =>
    ⟨0, s, if s.machine.Flags op then
      UnitQuery.assemble body (FreeM.lift (.whileCode op body) >>= next)
    else next ()⟩

/-- Resolve guesses along one path using the shared fuel interpreter. -/
@[simps]
def interpreter :
    FuelExecMonad.Interpreter (NWordRAM w k) (NRAMState w k) (RAMCost w) where
  step := step choices
  step_bind := by
    intro α β γ q next cont s
    cases q <;> simp [UnitQuery.assemble_bind]
    split <;> simp [UnitQuery.assemble_bind, bind_assoc]

/-- Run a program with a supplied sequence of words and an external fuel budget. -/
abbrev execute (fuel : Nat) (program : Prog (NWordRAM w k) α)
    (s : NRAMState w k) : Option (AddWriter (RAMCost w) α × FuelExecState (NRAMState w k)) :=
  FuelExecMonad.execute (interpreter choices).toModel fuel program s

/-- A guess writes one whole word, costs one time unit, and accesses no memory cells. -/
@[grind =] theorem execute_guess_succ (fuel : Nat) (dst : Register k) (s : NRAMState w k) :
    execute choices (fuel + 1) (FreeM.lift (.guess dst)) s =
      some (⟨(), ⟨1, ∅⟩⟩,
        ⟨⟨s.machine.writeRegister dst (choices s.choiceIndex), s.choiceIndex + 1⟩, fuel⟩) := by
  simp

/-- Selecting a branch consumes fuel and leaves the next choice for the selected block. -/
@[simp, grind =] theorem execute_branch_succ (fuel : Nat) (op : CmpOp)
    (yes no : Prog (NWordRAM w k) Unit) (s : NRAMState w k) :
    execute choices (fuel + 1) (branch op yes no) s =
      if s.machine.Flags op then execute choices fuel yes s else execute choices fuel no s := by
  simp only [branch, FuelExecMonad.execute_lift_succ, interpreter_step, step]
  split <;> simp only [UnitQuery.assemble_instructions, zero_add] <;> exact Option.bind_fun_some _

@[simp, grind =] theorem execute_while_zero (op : CmpOp)
    (body : Prog (NWordRAM w k) Unit) (s : NRAMState w k) :
    execute choices 0 (whileLoop op body) s = none := by
  simp [whileLoop]

/-- A loop test uses one fuel unit. Guesses in its body are resolved on each iteration. -/
@[grind =] theorem execute_while_succ (fuel : Nat) (op : CmpOp)
    (body : Prog (NWordRAM w k) Unit) (s : NRAMState w k) :
    execute choices (fuel + 1) (whileLoop op body) s =
      if s.machine.Flags op then execute choices fuel (do body; whileLoop op body) s
      else some (⟨(), 0⟩, ⟨s, fuel⟩) := by
  simp only [whileLoop, FuelExecMonad.execute_lift_succ, interpreter_step, step,
    UnitQuery.assemble_instructions_seq]
  split
  · simp only [bind_pure, zero_add]
    exact Option.bind_fun_some _
  · simp

/-- Completion along a given path with exact final state and cost, hiding the fuel budget. -/
def Completes (program : Prog (NWordRAM w k) Unit) (s : NRAMState w k)
    (cost : RAMCost w) (final : NRAMState w k) : Prop :=
  ∃ fuel, execute choices fuel program s = some (⟨(), cost⟩, ⟨final, 0⟩)

/-- Each instruction preserves or advances the position in the choice sequence. -/
theorem choiceIndex_le_step (q : NWordRAM w k α)
    (next : α → Prog (NWordRAM w k) β) (s : NRAMState w k) :
    s.choiceIndex ≤ (step choices q next s).machine.choiceIndex := by
  cases q <;> simp

variable {choices} {other : Nat → Word w}

private theorem step_eq_of_eqOn (q : NWordRAM w k α)
    (next : α → Prog (NWordRAM w k) β) (s : NRAMState w k)
    (agree : Set.EqOn choices other
      (Set.Ico s.choiceIndex (step choices q next s).machine.choiceIndex)) :
    step choices q next s = step other q next s := by
  cases q <;> simp only [step] at agree ⊢
  simp [agree ⟨le_rfl, Nat.lt_succ_self _⟩]

variable {fuel : Nat} {program : Prog (NWordRAM w k) α}
  {s : NRAMState w k} {result : AddWriter (RAMCost w) α} {final : FuelExecState (NRAMState w k)}

/-- A successful execution never rewinds the choice sequence. -/
theorem choiceIndex_le_of_execute (h : execute choices fuel program s = some (result, final)) :
    s.choiceIndex ≤ final.machine.choiceIndex :=
  FuelExecMonad.execute_invariant (fun s _ t => s.choiceIndex ≤ t.choiceIndex)
    (fun _ => le_rfl) (fun _ _ _ _ _ => le_trans) (choiceIndex_le_step choices) h

/-- A successful path depends only on the words it actually consumed. -/
theorem execute_of_eqOn (h : execute choices fuel program s = some (result, final))
    (agree : Set.EqOn choices other (Set.Ico s.choiceIndex final.machine.choiceIndex)) :
    execute other fuel program s = some (result, final) := by
  simp only [FuelExecMonad.execute_eq_run] at h ⊢
  induction fuel generalizing program s result with
  | zero => cases program <;> exact h
  | succ fuel ih =>
    cases program with
    | pure => exact h
    | liftBind q next =>
      simp only [FuelExecMonad.Interpreter.run, interpreter_step] at h ⊢
      obtain ⟨⟨r, t⟩, hr, ht⟩ := Option.bind_eq_some_iff.mp h
      cases ht
      -- Split the consumed interval at the index just after this instruction.
      have hrest := agree.mono (Set.Ico_subset_Ico_left (choiceIndex_le_step choices q next s))
      have hrun := ih hrest hr
      rw [← FuelExecMonad.execute_eq_run] at hr
      have hfirst := agree.mono (Set.Ico_subset_Ico_right (choiceIndex_le_of_execute hr))
      rw [← step_eq_of_eqOn q next s hfirst, hrun]
      rfl

/-! ## Deterministic programs -/

/-- Embed one deterministic instruction, recursively translating branch and loop bodies. -/
@[simp] def ofQuery {α : Type} : WordRAM w k α → NWordRAM w k α
  | .nop => .nop
  | .set dst value => .set dst value
  | .copy dst src => .copy dst src
  | .load dst addr => .load dst addr
  | .store addr src => .store addr src
  | .unop op dst => .unop op dst
  | .binop op dst x y => .binop op dst x y
  | .bnot dst src => .bnot dst src
  | .cmp op x y => .cmp op x y
  | .clearFlag op => .clearFlag op
  | .branchCode op yes no => .branchCode op (block yes) (block no)
  | .whileCode op body => .whileCode op (block body)
where
  /-- Recurse structurally through nested instructions so concrete programs reduce in Lean. -/
  block : List (WordRAM w k Unit) → List (NWordRAM w k Unit)
    | [] => []
    | q :: qs => ofQuery q :: block qs

@[simp] theorem ofQuery.block_eq_map (code : List (WordRAM w k Unit)) :
    ofQuery.block code = code.map ofQuery := by
  induction code <;> simp_all [ofQuery.block]

/-- Run deterministic code in a nondeterministic program without consuming any guesses. -/
abbrev ofDeterministic (program : Prog (WordRAM w k) α) : Prog (NWordRAM w k) α :=
  program.reduceProg ⟨fun q => FreeM.lift (ofQuery q)⟩

private theorem instructions_ofDeterministic (p : Prog (WordRAM w k) Unit) :
    UnitQuery.instructions result_type (ofDeterministic p) =
      (WordRAM.Internal.instructions p).map ofQuery := by
  induction p with
  | pure _ => rfl
  | liftBind q next ih =>
    cases WordRAM.result_type q
    change UnitQuery.instructions result_type
      (.liftBind (ofQuery q) (fun a => ofDeterministic (next a))) = _
    simp only [UnitQuery.instructions, WordRAM.Internal.instructions, List.map_cons, ih]

@[simp] theorem ofDeterministic_branch (op : CmpOp) (yes no : Prog (WordRAM w k) Unit) :
    ofDeterministic (WordRAM.branch op yes no) =
      branch op (ofDeterministic yes) (ofDeterministic no) := by
  simp only [branch, WordRAM.branch, instructions_ofDeterministic]
  simp [ofDeterministic, Prog.reduceProg]

@[simp] theorem ofDeterministic_whileLoop (op : CmpOp) (body : Prog (WordRAM w k) Unit) :
    ofDeterministic (WordRAM.whileLoop op body) = whileLoop op (ofDeterministic body) := by
  simp only [whileLoop, WordRAM.whileLoop, instructions_ofDeterministic]
  simp [ofDeterministic, Prog.reduceProg]

@[simp] theorem ofDeterministic_whileCompare (op : CmpOp) (x y : Register k)
    (body : Prog (WordRAM w k) Unit) :
    ofDeterministic (WordRAM.whileCompare op x y body) =
      whileCompare op x y (ofDeterministic body) := by
  have h := ofDeterministic_whileLoop (w := w) (k := k) op
  simp only [ofDeterministic, Prog.reduceProg] at h
  simp [ofDeterministic, Prog.reduceProg, WordRAM.whileCompare, whileCompare, h]

-- WordRAM sequences a list with `forM`, while NWordRAM assembles it with its continuation.
private theorem ofDeterministic_forM (code : List (WordRAM w k Unit))
    (next : Unit → Prog (WordRAM w k) α) :
    ofDeterministic (code.forM (fun q => FreeM.lift q) >>= next) =
      UnitQuery.assemble (code.map ofQuery) (ofDeterministic (next ())) := by
  induction code with
  | nil => rfl
  | cons q rest ih =>
    exact congrArg (fun p => FreeM.liftBind (ofQuery q) (fun _ => p)) ih

variable (choices)

/-- Embedding commutes with a single step, including the code scheduled by a flag test. -/
theorem step_ofDeterministic (q : WordRAM w k α) (next : α → Prog (WordRAM w k) β)
    (s : NRAMState w k) :
    step choices (ofQuery q) (fun a => ofDeterministic (next a)) s =
      let pending := WordRAM.step q next s.machine
      ⟨pending.cost, {s with machine := pending.machine}, ofDeterministic pending.program⟩ := by
  cases q <;> simp only [ofQuery, ofQuery.block_eq_map, step, WordRAM.step]
  all_goals split <;> simp only [ofDeterministic_forM]
  simp [ofDeterministic, Prog.reduceProg]

/-- Every fuel budget gives the same result, cost, physical state and remaining fuel.
The starting choice index is preserved even when the code follows an earlier guess. -/
theorem execute_ofDeterministic (fuel : Nat) (program : Prog (WordRAM w k) α)
    (s : NRAMState w k) :
    execute choices fuel (ofDeterministic program) s =
      (WordRAM.execute fuel program s.machine).map fun (result, final) =>
        (result, ⟨{s with machine := final.machine}, final.fuel⟩) := by
  simp only [FuelExecMonad.execute_eq_run]
  induction fuel generalizing program s with
  | zero => cases program <;> rfl
  | succ fuel ih =>
    cases program with
    | pure _ => rfl
    | liftBind q next =>
      change (interpreter choices).run (fuel + 1)
        (.liftBind (ofQuery q) (fun a => ofDeterministic (next a))) s = _
      simp only [FuelExecMonad.Interpreter.run, interpreter_step, step_ofDeterministic,
        WordRAM.interpreter, ih, Option.bind_eq_bind, Option.bind_map, Option.map_bind]
      rfl

/-- A successful embedded run is exactly a deterministic run with unchanged choice index. -/
@[simp] theorem execute_ofDeterministic_eq_some_iff (fuel : Nat)
    (program : Prog (WordRAM w k) α) (s : NRAMState w k) (result : AddWriter (RAMCost w) α)
    (final : NRAMState w k) (remaining : Nat) :
    execute choices fuel (ofDeterministic program) s = some (result, ⟨final, remaining⟩) ↔
      WordRAM.execute fuel program s.machine = some (result, ⟨final.machine, remaining⟩) ∧
        final.choiceIndex = s.choiceIndex := by
  rw [execute_ofDeterministic]
  cases final
  cases WordRAM.execute fuel program s.machine <;> grind

/-- Embedding preserves and reflects completion with the exact same cost. -/
@[simp] theorem completes_ofDeterministic_iff (program : Prog (WordRAM w k) Unit)
    (s : NRAMState w k) (cost : RAMCost w) (final : NRAMState w k) :
    Completes choices (ofDeterministic program) s cost final ↔
      WordRAM.Completes program s.machine cost final.machine ∧
        final.choiceIndex = s.choiceIndex := by
  simp only [Completes, WordRAM.Completes, execute_ofDeterministic_eq_some_iff, exists_and_right]

end NWordRAM

end Algolean.Algorithms

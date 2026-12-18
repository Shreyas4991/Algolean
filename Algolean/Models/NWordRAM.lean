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

A `WordRAM` program works with `k` registers that each hold a `w`-bit word. `NWordRAM w k`
adds one instruction, `guess dst`, which writes an arbitrary word into register `dst`.
For example, a program can guess a word, compare it with another register, and branch
on the result. Like other instructions, `guess` returns `Unit`.

To run the program along one path, supply a sequence of words called `choices`.
Each time the program executes `guess`, it reads `choices choiceIndex` and advances
`choiceIndex` by one. The interpreter keeps both the sequence and the index outside RAM.
As `execute_of_eqOn` shows, you can replay a successful run with any sequence that agrees
on the words the program read.

Each guess costs one unit of time and accesses no memory cells. All other instructions
have the same costs as in `WordRAM`. The interpreter also uses one unit of fuel per
instruction, including each branch or loop test. If it needs to execute another
instruction after the fuel runs out, it returns `none`.

Use `ofDeterministic` to include a `WordRAM` program anywhere in an `NWordRAM` program.
The theorem `execute_ofDeterministic` shows that the program runs exactly as it would
in `WordRAM` and leaves the next word available for a later guess.

The choice to guess a whole word at a time follows the bounded RAM model in
[Arithmetic tensor geometry, §9](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf).
The caller decides which paths to accept and how much weight to give each path.
-/

@[expose] public section

namespace Algolean.Algorithms

open Cslib
open WordRAM (Word Register UnOp BinOp CmpOp RAMState RAMCost)

/-- `NWordRAM w k` adds a guess instruction to `WordRAM w k`. Programs can guess words
inside branches and loops. -/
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
  /-- `guess dst` writes the next word from the choice sequence into register `dst`. -/
  | guess (dst : Register k) : NWordRAM w k Unit
  | branchCode (op : CmpOp) (yes no : List (NWordRAM w k Unit)) : NWordRAM w k Unit
  | whileCode (op : CmpOp) (body : List (NWordRAM w k Unit)) : NWordRAM w k Unit

/-- `NRAMState` tracks the state of the RAM and the position of the next guess. -/
@[ext]
structure NRAMState (w k : Nat) where
  /-- `machine` holds the contents of memory, the registers, and the comparison flags. -/
  machine : RAMState w k
  /-- `choiceIndex` tells the interpreter which word to read on the next guess. -/
  choiceIndex : Nat := 0

/-- `init machine` keeps the supplied RAM state and starts at the first word in the sequence. -/
@[simps] def NRAMState.init (machine : RAMState w k) : NRAMState w k := ⟨machine, 0⟩

/-- The initial state has zeros in memory and all registers, all flags cleared, and a
choice index of zero. -/
abbrev NRAMState.zero : NRAMState w k := init RAMState.zero

namespace NWordRAM

variable {w k : Nat}

/-- Every instruction returns `Unit`, so Lean code cannot read a guessed word directly
from the instruction's return value. -/
theorem result_type (q : NWordRAM w k α) : α = Unit := by
  cases q <;> rfl

/-- `branch op yes no` runs `yes` if the flag for `op` is set and `no` otherwise. -/
def branch (op : CmpOp) (yes no : Prog (NWordRAM w k) Unit) : Prog (NWordRAM w k) Unit := do
  NWordRAM.branchCode op (UnitQuery.instructions result_type yes)
    <| UnitQuery.instructions result_type no

/-- `flag op` checks the current flag for `op` without repeating the comparison. -/
def flag (op : CmpOp) : Prog.Condition (NWordRAM w k) := branch op

/-- `test op x y` compares registers `x` and `y` each time the program tests the condition. -/
def test (op : CmpOp) (x y : Register k) : Prog.Condition (NWordRAM w k) := fun yes no => do
  cmp (w := w) op x y
  branch op yes no

@[simp, grind =] theorem ifThenElse_flag (op : CmpOp) (yes no : Prog (NWordRAM w k) Unit) :
    Prog.ifThenElse (flag op) yes no = branch op yes no := rfl

@[simp, grind =] theorem ifThenElse_test (op : CmpOp) (x y : Register k)
    (yes no : Prog (NWordRAM w k) Unit) :
    Prog.ifThenElse (test op x y) yes no = (do cmp (w := w) op x y; branch op yes no) := rfl

/-- `whileLoop op body` runs `body` as long as the flag for `op` stays set. -/
def whileLoop (op : CmpOp) (body : Prog (NWordRAM w k) Unit) : Prog (NWordRAM w k) Unit := do
  NWordRAM.whileCode op
    <| UnitQuery.instructions result_type body

/-- `whileCompare` compares `x` and `y` before the first iteration and after each run
of `body`. The loop stops when the comparison is false. -/
def whileCompare (op : CmpOp) (x y : Register k) (body : Prog (NWordRAM w k) Unit) :
    Prog (NWordRAM w k) Unit := do
  cmp (w := w) op x y
  whileLoop op (do body; cmp (w := w) op x y)

variable (choices : Nat → Word w)

/-- `step` executes one instruction and returns its cost, the updated state, and the code
to run next. Only `guess` reads a word from `choices` and advances the index. -/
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

/-- The interpreter uses `choices` to supply the guesses for one execution path. -/
@[simps]
def interpreter :
    FuelExecMonad.Interpreter (NWordRAM w k) (NRAMState w k) (RAMCost w) where
  step := step choices
  step_bind := by
    intro α β γ q next cont s
    cases q <;> simp [UnitQuery.assemble_bind]
    split <;> simp [UnitQuery.assemble_bind, bind_assoc]

/-- `execute` runs `program` from state `s` with the given choices and fuel budget.
It returns the result, cost, final state, and unused fuel, or `none` if it runs out of fuel. -/
abbrev execute (fuel : Nat) (program : Prog (NWordRAM w k) α)
    (s : NRAMState w k) : Option (AddWriter (RAMCost w) α × FuelExecState (NRAMState w k)) :=
  FuelExecMonad.execute (interpreter choices).toModel fuel program s

/-- A guess writes the next word to `dst` and advances the index. It costs one unit of
time, uses one unit of fuel, and accesses no memory cells. -/
@[grind =] theorem execute_guess_succ (fuel : Nat) (dst : Register k) (s : NRAMState w k) :
    execute choices (fuel + 1) (FreeM.lift (.guess dst)) s =
      some (⟨(), ⟨1, ∅⟩⟩,
        ⟨⟨s.machine.writeRegister dst (choices s.choiceIndex), s.choiceIndex + 1⟩, fuel⟩) := by
  simp

/-- The interpreter spends one unit of fuel to select a branch. The selected branch
starts with the same choice index. -/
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

/-- Each loop test uses one unit of fuel. If the flag is set, the interpreter runs
the body and tests the flag again. Otherwise, the loop ends immediately. -/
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

/-- `Completes choices program s cost final` means that, for some fuel budget, the program
runs from `s` to `final` with exactly the given cost and uses all the fuel. -/
def Completes (program : Prog (NWordRAM w k) Unit) (s : NRAMState w k)
    (cost : RAMCost w) (final : NRAMState w k) : Prop :=
  ∃ fuel, execute choices fuel program s = some (⟨(), cost⟩, ⟨final, 0⟩)

/-- An instruction can leave the choice index unchanged or move it forward. -/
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

/-- When a run succeeds, the final choice index is at least as large as the initial index. -/
theorem choiceIndex_le_of_execute (h : execute choices fuel program s = some (result, final)) :
    s.choiceIndex ≤ final.machine.choiceIndex :=
  FuelExecMonad.execute_invariant (fun s _ t => s.choiceIndex ≤ t.choiceIndex)
    (fun _ => le_rfl) (fun _ _ _ _ _ => le_trans) (choiceIndex_le_step choices) h

/-- Changing words that a successful run never read leaves its result, cost, final state,
and remaining fuel unchanged. -/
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

/-- `ofQuery` translates a `WordRAM` instruction into `NWordRAM`. For branches and loops,
it also translates the instructions inside each block. -/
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
  /-- `block` translates each instruction in the list in order. -/
  block : List (WordRAM w k Unit) → List (NWordRAM w k Unit)
    | [] => []
    | q :: qs => ofQuery q :: block qs

@[simp] theorem ofQuery.block_eq_map (code : List (WordRAM w k Unit)) :
    ofQuery.block code = code.map ofQuery := by
  induction code <;> simp_all [ofQuery.block]

/-- `ofDeterministic` converts a `WordRAM` program into an `NWordRAM` program without guesses. -/
abbrev ofDeterministic (program : Prog (WordRAM w k) α) : Prog (NWordRAM w k) α :=
  program.mapQueries ofQuery

@[simp] theorem ofDeterministic_branch (op : CmpOp) (yes no : Prog (WordRAM w k) Unit) :
    ofDeterministic (WordRAM.branch op yes no) =
      branch op (ofDeterministic yes) (ofDeterministic no) := by
  simp [branch, WordRAM.branch, UnitQuery.instructions_mapQueries WordRAM.result_type]

@[simp] theorem ofDeterministic_whileLoop (op : CmpOp) (body : Prog (WordRAM w k) Unit) :
    ofDeterministic (WordRAM.whileLoop op body) = whileLoop op (ofDeterministic body) := by
  simp [whileLoop, WordRAM.whileLoop, UnitQuery.instructions_mapQueries WordRAM.result_type]

@[simp] theorem ofDeterministic_whileCompare (op : CmpOp) (x y : Register k)
    (body : Prog (WordRAM w k) Unit) :
    ofDeterministic (WordRAM.whileCompare op x y body) =
      whileCompare op x y (ofDeterministic body) := by
  change (do FreeM.lift (cmp (w := w) op x y); ofDeterministic (WordRAM.whileLoop op _)) = _
  rw [ofDeterministic_whileLoop]
  simp [whileCompare]

variable (choices)

/-- A translated instruction has the same cost and effect on RAM as the original.
After a branch or loop test, the interpreter also selects the same code to run next,
translated into `NWordRAM`. -/
theorem step_ofDeterministic (q : WordRAM w k α) (next : α → Prog (WordRAM w k) β)
    (s : NRAMState w k) :
    step choices (ofQuery q) (fun a => ofDeterministic (next a)) s =
      let pending := WordRAM.step q next s.machine
      ⟨pending.cost, {s with machine := pending.machine}, ofDeterministic pending.program⟩ := by
  cases q <;> simp only [ofQuery, ofQuery.block_eq_map, step, WordRAM.step]
  all_goals split <;> simp [UnitQuery.mapQueries_assemble]

/-- For any given fuel budget, the translated program runs out of fuel exactly when the
original does. If both succeed, they return the same result, cost, RAM state, and unused
fuel. The translated program leaves the choice index unchanged. -/
theorem execute_ofDeterministic (fuel : Nat) (program : Prog (WordRAM w k) α)
    (s : NRAMState w k) :
    execute choices fuel (ofDeterministic program) s =
      (WordRAM.execute fuel program s.machine).map fun (result, final) =>
        (result, ⟨{s with machine := final.machine}, final.fuel⟩) :=
  FuelExecMonad.execute_mapQueries ofQuery (fun t => {s with machine := t})
    (fun q next t => step_ofDeterministic choices q next {s with machine := t})
    fuel program s.machine


/-- A successful `NWordRAM` run of the translated program corresponds exactly to a successful
`WordRAM` run with the same result, cost, final RAM state, and unused fuel. The final choice
index must equal the starting index.
This lemma uses `simp↓` so we rewrite before simplifying `ofDeterministic program`. -/
@[simp↓]
theorem execute_ofDeterministic_eq_some_iff (fuel : Nat)
    (program : Prog (WordRAM w k) α) (s : NRAMState w k) (result : AddWriter (RAMCost w) α)
    (final : NRAMState w k) (remaining : Nat) :
    execute choices fuel (ofDeterministic program) s = some (result, ⟨final, remaining⟩) ↔
      WordRAM.execute fuel program s.machine = some (result, ⟨final.machine, remaining⟩) ∧
        final.choiceIndex = s.choiceIndex := by
  rw [execute_ofDeterministic]
  cases final
  cases WordRAM.execute fuel program s.machine <;> grind

/-- The translated program finishes with cost `cost` in state `final` exactly when the
original finishes with that cost in RAM state `final.machine` and `final.choiceIndex`
equals the starting index.
This lemma uses `simp↓` so we rewrite before simplifying `ofDeterministic program`. -/
@[simp↓]
theorem completes_ofDeterministic_iff (program : Prog (WordRAM w k) Unit)
    (s : NRAMState w k) (cost : RAMCost w) (final : NRAMState w k) :
    Completes choices (ofDeterministic program) s cost final ↔
      WordRAM.Completes program s.machine cost final.machine ∧
        final.choiceIndex = s.choiceIndex := by
  simp only [Completes, WordRAM.Completes, execute_ofDeterministic_eq_some_iff, exists_and_right]

end NWordRAM

end Algolean.Algorithms

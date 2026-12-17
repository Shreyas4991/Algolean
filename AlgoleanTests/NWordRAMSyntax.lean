/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Models.NWordRAMSyntax
public import Algolean.Models.SingleTapeNTMSyntax

/-!
# Nondeterministic WordRAM notation

Check the generated instructions and control flow, including blocks nested across models.
-/

@[expose] public section

namespace AlgoleanTests.NWordRAMSyntax

open Algolean.Algorithms Cslib

-- The header opens the model and the shared word types only inside the block.
example : (do [WordRAM 8 2]
    let r : Register 2 := 0
    ifₚ flag CmpOp.eq then
      inc r
    else
      nop) = WordRAM.branch .eq (FreeM.lift (.unop .inc 0)) (FreeM.lift .nop) := rfl

example : (do [NWordRAM 8 2]
    let r : Register 2 := 0
    ifₚ flag CmpOp.eq then
      guess r
    else
      nop) = NWordRAM.branch .eq (FreeM.lift (.guess 0)) (FreeM.lift .nop) := rfl

-- Neither the keyword nor the block parser interferes with ordinary Lean code.
example (guess : Nat) : (do
    [guess]
    [guess] : List Nat) = [guess] := rfl

-- Tape machines use the same `do […]` prefix.
open scoped NTMQuery in
example : (do [NWordRAM 8 2] guess 0) = FreeM.lift (.guess 0) := rfl

/--
info: do
  FreeM.lift (guess 0)
  FreeM.lift (1 ←ᵣ 0 + 1) : Prog (NWordRAM 8 2) Unit
-/
#guard_msgs in
#check (do [NWordRAM 8 2]
  guess 0
  1 ←ᵣ 0 + 1)

open WordRAM (Register Word)

section Standalone

open scoped NWordRAM

/-- info: fun dst ↦ guess dst : Register 4 → NWordRAM 8 4 Unit -/
#guard_msgs in
#check fun (dst : Register 4) => NWordRAM.guess (w := 8) dst

/-- info: fun dst x y ↦ dst ←ᵣ x + y : Register 4 → Register 4 → Register 4 → NWordRAM 8 4 Unit -/
#guard_msgs in
#check fun (dst x y : Register 4) => NWordRAM.binop (w := 8) .add dst x y

/-- info: 0 <ᵣ 1 : Prog.Condition (NWordRAM 8 4) -/
#guard_msgs in
#check NWordRAM.test (w := 8) (k := 4) .ult 0 1

end Standalone

-- A guess inside a loop stays in the body, even when the body is repeated.
example (x y : Register k) (n : Nat) : (do [NWordRAM w k]
    ifₚ x <ᵣ y then
      whileₚ .ult x y do
        guess x
    else
      repeat [n]
        guess y) =
      Prog.ifThenElse (NWordRAM.test .ult x y)
        (NWordRAM.whileCompare .ult x y (FreeM.lift (.guess x)))
        (Prog.repeatLoop (fun yes _ => yes) (FreeM.lift (.guess y)) n) := rfl

-- The notation adds no steps or choices.
example : (NWordRAM.execute (fun _ => 41) 2 (do [NWordRAM 8 1]
    guess 0
    inc 0) NRAMState.zero).map
      (fun r => (r.snd.machine.machine.Registers 0, r.snd.machine.choiceIndex,
        r.fst.tell.time, r.snd.fuel)) = some (42, 1, 2, 0) := by decide

-- The embedded loop uses the first guess and leaves the next word for the second guess.
example : (NWordRAM.execute (fun i => if i = 0 then 1 else 7) 7 (do [NWordRAM 8 2]
    guess 0
    ofDeterministic (do [WordRAM 8 2]
      whileₚ .ult 1 0 do
        inc 1)
    guess 0) NRAMState.zero).map (fun (result, s) =>
      (s.machine.machine.Registers 0, s.machine.machine.Registers 1, s.machine.choiceIndex,
        result.tell.time, s.fuel)) = some (7, 1, 2, 5, 0) := by decide

-- A completion proof transfers directly, even when the program starts with a loop.
example (choices : Nat → Word w) (body : Prog (WordRAM w k) Unit)
    (s t : WordRAM.RAMState w k) (cost : WordRAM.RAMCost w) (i : Nat)
    (h : WordRAM.Completes (WordRAM.whileLoop .eq body) s cost t) :
    NWordRAM.Completes choices (NWordRAM.ofDeterministic (do [WordRAM w k]
      whileₚ .eq do
        body)) ⟨s, i⟩ cost ⟨t, i⟩ := by
  simpa using h

section BothScopes

open scoped WordRAM NWordRAM Prog

-- All instruction forms elaborate at the same width and register count.
example (dst x y : Register k) (value : Word w) : (do [NWordRAM w k]
    guess dst
    dst ←ᵣ imm[value]
    inc dst
    dec dst
    dst ←ᵣ x
    dst ←ᵣ x + y
    dst ←ᵣ x - y
    dst ←ᵣ x &&& y
    dst ←ᵣ x ||| y
    dst ←ᵣ x ^^^ y
    dst ←ᵣ x <<< y
    dst ←ᵣ x >>> y
    dst ←ᵣ ~~~x
    dst ←ᵣ mem[x]
    mem[x] ←ᵣ dst
    reset .eq
    nop) = UnitQuery.assemble
      [.guess dst, .set dst value, .unop .inc dst, .unop .dec dst, .copy dst x,
       .binop .add dst x y, .binop .sub dst x y, .binop .band dst x y, .binop .bor dst x y,
       .binop .bxor dst x y, .binop .shl dst x y, .binop .shr dst x y,
       .bnot dst x, .load dst x, .store x dst, .clearFlag .eq, .nop] (pure ()) := rfl

/-- A deterministic block can specify its query type through an abbreviation. -/
abbrev SmallRAM := WordRAM 2 1

example (x y : Register k) : (do [NWordRAM w k]
    let inner := do [SmallRAM]
      0 ←ᵣ imm[1]
    let _ := inner
    ifₚ x =ᵣ y then
      whileₚ .eq do
        guess x
        reset .eq
    else
      inc y) =
      Prog.ifThenElse (NWordRAM.test .eq x y)
        (NWordRAM.whileLoop .eq (do FreeM.lift (.guess x); FreeM.lift (.clearFlag .eq)))
        (FreeM.lift (.unop .inc y)) := rfl

example : (do [SmallRAM]
    let inner := do [NWordRAM 8 4]
      guess 3
      inc 3
    let _ := inner
    whileₚ .eq do
      reset .eq) =
      WordRAM.whileLoop .eq (FreeM.lift (.clearFlag .eq)) := rfl

-- Opening both scopes cannot give a deterministic program a guess instruction.
example : True := by
  fail_if_success have _ := do [WordRAM 8 2] guess 0
  trivial

end BothScopes

end AlgoleanTests.NWordRAMSyntax

/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Models.WordRAM

/-!
# Notation for Word-RAM programs

Start a program with `do [WordRAM w k]` to specify its word width and register count.
The block opens `WordRAM` and enables `Prog` notation locally, including in branches
and loops. Use `open scoped WordRAM Prog` for notation outside typed blocks.

## Instructions

The names below refer to registers. In `mem[addr]`, the address is held in register `addr`.

- `dst ←ᵣ x + y`: add two registers and store the result in `dst`.
  Subtraction and bitwise operations use the same form.
- `dst ←ᵣ ~~~src`: flip every bit of `src` and store the result in `dst`.
- `dst ←ᵣ src`: copy a register.
- `dst ←ᵣ imm[value]`: set a register to a constant.
- `dst ←ᵣ mem[addr]`: load a memory cell into a register.
- `mem[addr] ←ᵣ src`: store a register in a memory cell.
- `reset op`: set the selected comparison flag to false.
- `nop`: leave the machine state unchanged and charge one time unit.

Write each word operation as a separate instruction. Parenthesize compound Lean
expressions used as register arguments. Assignment has precedence 10.

## Branches and loops

- `ifₚ condition then ... else ...`: run the selected body.
  Use `flag op` to check an existing flag, or `test op x y` to compare two registers.
- `whileₚ op do ...`: repeat while the selected flag is true.
  The body must update the flag if the loop is to stop.
- `whileₚ op x y do ...`: compare registers before each iteration and stop when
  the comparison is false.
- `repeat [n]`: run an indented body `n` times.

Branch and loop bodies return `Unit`. Comparisons cost one time unit; checking an
existing flag costs no time. The notation expands to the definitions in `WordRAM.lean`
and adds no operations of its own.
-/

@[expose] public section

namespace Algolean.Algorithms.Prog

section ControlFlowNotation

/-- Model-controlled `if` inside a `do` block; enable with `open scoped Prog`. -/
scoped syntax "ifₚ " term " then " doSeq ppDedent(ppLine) "else " doSeq : doElem

scoped macro_rules
  | `(doElem| ifₚ $condition then $yes else $no) =>
    `(doElem| Prog.ifThenElse $condition (do $yes) (do $no))

/-- Repeat an indented `Unit` body a fixed number of times; enable with `open scoped Prog`. -/
scoped macro "repeat " "[" count:term "]" ppLine body:doSeq : doElem =>
  `(doElem| Prog.repeatLoop (fun yes _ => yes) (do $body) $count)

end ControlFlowNotation

end Algolean.Algorithms.Prog

namespace Algolean.Algorithms.WordRAM

open Lean Elab Term PrettyPrinter Delaborator

namespace Internal

private meta def openWordTypes (ctx : Core.Context) : Core.Context :=
  let shared := [`BinOp, `CmpOp, `Register, `UnOp, `Word]
  let decls := shared.map fun n => OpenDecl.explicit n (``WordRAM ++ n)
  { ctx with openDecls := decls ++ ctx.openDecls }

private meta def openModel (model : Name) (ctx : Core.Context) : Core.Context :=
  openWordTypes { ctx with openDecls := .simple model [] :: ctx.openDecls }

/-- Print the operation names in the form matched by the generated register notation. -/
meta def delabOp : Delab :=
  withTheReader Core.Context openWordTypes delabApp

set_option hygiene false in
/-- Install the shared notation and its pretty-printers in a RAM namespace.
Resolve constructor names at the call site so each scope uses its own queries. -/
scoped macro (name := declareRAMNotation) "declare_ram_notation" : command =>
  `(
    attribute [scoped app_delab binop, scoped app_delab unop, scoped app_delab test]
      Algolean.Algorithms.WordRAM.Internal.delabOp
    /-- Compare the contents of two registers for equality. -/
    scoped notation:50 x:51 " =ᵣ " y:51 => test CmpOp.eq x y
    /-- Compare the contents of two registers as unsigned words. -/
    scoped notation:50 x:51 " <ᵣ " y:51 => test CmpOp.ult x y
    /-- Indented looping syntax over an existing machine comparison flag. -/
    scoped macro "whileₚ " op:term:max " do " body:doSeq : doElem =>
      `(doElem| whileLoop $$op (do $$body))
    /-- Indented looping syntax that performs a fresh register comparison each time. -/
    scoped macro "whileₚ " op:term:max x:term:max y:term:max " do " body:doSeq : doElem =>
      `(doElem| whileCompare $$op $$x $$y (do $$body))
    /-- Add two source registers into the destination. -/
    scoped notation:10 (name := ramAdd) dst:max " ←ᵣ " x:max " + " y:max =>
      binop BinOp.add dst x y
    /-- Subtract the second source register from the first into the destination. -/
    scoped notation:10 (name := ramSub) dst:max " ←ᵣ " x:max " - " y:max =>
      binop BinOp.sub dst x y
    /-- Increase the word in the destination register by one. -/
    scoped notation:10 (name := ramInc) "inc" dst:max =>
      unop UnOp.inc dst
    /-- Decrease the word in the destination register by one. -/
    scoped notation:10 (name := ramDec) "dec" dst:max =>
      unop UnOp.dec dst
    /-- Bitwise AND of two source registers into the destination. -/
    scoped notation:10 (name := ramAnd) dst:max " ←ᵣ " x:max " &&& " y:max =>
      binop BinOp.band dst x y
    /-- Bitwise OR of two source registers into the destination. -/
    scoped notation:10 (name := ramOr) dst:max " ←ᵣ " x:max " ||| " y:max =>
      binop BinOp.bor dst x y
    /-- Bitwise XOR of two source registers into the destination. -/
    scoped notation:10 (name := ramXor) dst:max " ←ᵣ " x:max " ^^^ " y:max =>
      binop BinOp.bxor dst x y
    /-- Shift left by the word held in the second source register. -/
    scoped notation:10 (name := ramShl) dst:max " ←ᵣ " x:max " <<< " y:max =>
      binop BinOp.shl dst x y
    /-- Shift right by the word held in the second source register. -/
    scoped notation:10 (name := ramShr) dst:max " ←ᵣ " x:max " >>> " y:max =>
      binop BinOp.shr dst x y
    /-- Complement the source register into the destination. -/
    scoped notation:10 (name := ramNot) dst:max " ←ᵣ " "~~~" src:max =>
      bnot dst src
    /-- Copy the source register into the destination. -/
    scoped notation:10 (name := ramCopy) dst:max " ←ᵣ " src:max =>
      copy dst src
    /-- Set the destination register to an immediate word. -/
    scoped notation:10 (name := ramSet) dst:max " ←ᵣ " "imm[" value "]" =>
      set dst value
    /-- Load memory at the address held in a register into the destination. -/
    scoped notation:10 (name := ramLoad) dst:max " ←ᵣ " "mem[" addr "]" =>
      load dst addr
    /-- Store a source register at the address held in another register. -/
    scoped notation:10 (name := ramStore) "mem[" addr "]" " ←ᵣ " src:max =>
      store addr src
    /-- Do nothing for one time unit. -/
    scoped notation (name := ramNop) "nop" => nop
    /-- Reset the selected comparison flag to false, leaving other flags unchanged. -/
    scoped notation (name := ramReset) "reset " op:max => clearFlag op
  )

end Internal

open scoped Internal in
declare_ram_notation

-- The nondeterministic scope is installed by the separate NWordRAMSyntax module.
private meta def ramModels : List Name := [``WordRAM, `Algolean.Algorithms.NWordRAM]

-- Follow abbreviations here because the body must be parsed before term elaboration.
private meta partial def ramModel? (env : Environment) (name : Name) : Option Name := do
  if ramModels.contains name then return name
  let info ← env.find? name
  guard info.hints.isAbbrev
  ramModel? env (← (← info.value?).getLambdaBody.getAppFn.constName?)

-- Restrict the extra keywords to RAM blocks. In particular, leave a list at the
-- start of an ordinary Lean `do` block alone.
private meta def withRAMNotation (p : Parser.ParserFn) : Parser.ParserFn := fun c s =>
  let header := Parser.Term.dropParens s.stxStack.back
  let head := if header.isOfKind ``Parser.Term.app then header[0] else header
  let names := ResolveName.resolveGlobalName c.env c.options c.currNamespace c.openDecls head.getId
  let model? := names.findSome? (ramModel? c.env ·.1)
  if model?.isNone && !header.isAntiquots then s.mkUnexpectedError "expected a RAM query type"
  else
    Parser.adaptUncacheableContextFn (fun ctx =>
      let env := Parser.parserExtension.activateScoped ctx.env ``Prog
      let env := Parser.parserExtension.activateScoped env (model?.getD ``WordRAM)
      { ctx with env, tokens := (Parser.parserExtension.getState env).tokens }) p c s

-- Once the header is known to be RAM, prefer this parser over the generic
-- `do [queryType]` parser installed by the Turing machine scopes.
/-- Fix the instruction set, word width and register count for one RAM block. -/
@[term_parser (high + 1)]
meta def ramBlock := leading_parser
  "do " >> "[" >> Parser.termParser >> Parser.withFn withRAMNotation ("]" >> Parser.Term.doSeq)

-- Select the model's notation before elaborating each do element. Nested blocks
-- have their own model, word width and register count.
private meta partial def annotateInstructions (queryType : Term) (model : Name)
    (stx : Syntax) : TermElabM Syntax := do
  if stx.isOfKind ``ramBlock then
    return stx
  if stx.isOfKind choiceKind then
    if stx.getArgs.any (·.isOfKind ``ramBlock) then return stx
    if let some alt := stx.getArgs.find? (·.getKind.getPrefix == model) then
      return ← annotateInstructions queryType model alt
  let stx ← match stx with
    | .node info kind args => do
      let args ← args.mapM (annotateInstructions queryType model)
      pure (.node info kind args)
    | other => pure other
  -- Primitive instructions have parser names `ramAdd`, `ramCopy`, etc. in the model's scope.
  if let .str ns name := stx.getKind then
    if ns == model && name.startsWith "ram" then
      let instruction : Term := ⟨stx⟩
      return ← `(($instruction : $queryType Unit))
  return stx

/-- Resolve the query type once per block, including when it is given by an abbreviation. -/
@[term_elab ramBlock]
meta def Internal.elabRamBlock : TermElab := fun stx expectedType => do
  let `(do [$queryType:term] $body:doSeq) := stx | throwUnsupportedSyntax
  let query ← elabTerm queryType none
  let model := (← Meta.whnf query).getAppFn.constName?.getD .anonymous
  unless ramModels.contains model do throwUnsupportedSyntax
  let queryType ← exprToSyntax query
  let body : TSyntax ``Lean.Parser.Term.doSeq := ⟨← annotateInstructions queryType model body⟩
  let program ← withTheReader Core.Context (Internal.openModel model) do
    elabTerm (← `(open scoped Algolean.Algorithms.Prog $(mkIdent model):ident in
      (do $body : Prog $queryType Unit))) expectedType
  return mkMData (MData.empty.setName ``ramBlock model) program

/-- Restore a block's notation when printing it outside the scope in which it was elaborated. -/
@[delab mdata.Algolean.Algorithms.WordRAM.ramBlock]
meta def Internal.delabRamBlock : Delab := do
  let .mdata md _ ← SubExpr.getExpr | failure
  let model := md.getName ``ramBlock
  withoutModifyingEnv do
    activateScoped model
    withTheReader Core.Context (Internal.openModel model) <| SubExpr.withMDataExpr delab

end Algolean.Algorithms.WordRAM

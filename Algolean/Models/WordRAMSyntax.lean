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

Each assignment represents one machine instruction. The left side names the destination
register or memory cell. The right side specifies the word to write.

- `dst ←ᵣ x + y` adds the words in registers `x` and `y`. Subtraction and binary bitwise
  operations use the same form.
- `dst ←ᵣ ~~~src` complements the word in `src`.
- `dst ←ᵣ src` copies a register, and `dst ←ᵣ imm[value]` writes a constant.
- `dst ←ᵣ mem[addr]` and `mem[addr] ←ᵣ src` read and write the memory cell whose address
  is stored in register `addr`.
- `reset op` clears one comparison flag.
- `nop` consumes one time unit and leaves the machine state unchanged.

Assignment has precedence 10. Parenthesize compound Lean expressions used as register arguments.

## Branches and loops

- `ifₚ condition then ... else ...` runs the branch selected by the condition.
  Use `flag op` to check an existing flag or `test op x y` to compare two registers.
- `whileₚ op do ...` repeats while a flag is true. The body must clear the flag to stop the loop.
- `whileₚ op x y do ...` compares the registers before each iteration and stops when the
  comparison is false.
- `repeat [n]` runs an indented body `n` times.

Branch and loop bodies return `Unit`. A register comparison costs one time unit.
Reading an existing flag consumes one unit of interpreter fuel and no RAM time.
-/

@[expose] public section

namespace Algolean.Algorithms.Prog

section ControlFlowNotation

/-- `ifₚ condition then yes else no` lets the model select which of the two blocks to run.
Both blocks return `Unit`, so the choice stays inside the model. -/
scoped syntax "ifₚ " term " then " doSeq ppDedent(ppLine) "else " doSeq : doElem

/-- The expansion passes each branch to `Prog.ifThenElse` as a separate program. -/
scoped macro_rules
  | `(doElem| ifₚ $condition then $yes else $no) =>
    `(doElem| Prog.ifThenElse $condition (do $yes) (do $no))

/-- `repeat [n]` runs the indented body exactly `n` times. The condition passed to
`Prog.repeatLoop` always selects the body, so the count alone controls repetition. -/
scoped macro "repeat " "[" count:term "]" ppLine body:doSeq : doElem =>
  `(doElem| Prog.repeatLoop (fun yes _ => yes) (do $body) $count)

end ControlFlowNotation

end Algolean.Algorithms.Prog

namespace Algolean.Algorithms.WordRAM

open Lean Elab Term PrettyPrinter Delaborator

namespace Internal

/-- `openWordTypes` makes the shared register, word, and operation types available by their
short names during elaboration and pretty-printing. -/
private meta def openWordTypes (ctx : Core.Context) : Core.Context :=
  let shared := [`BinOp, `CmpOp, `Register, `UnOp, `Word]
  let decls := shared.map fun n => OpenDecl.explicit n (``WordRAM ++ n)
  { ctx with openDecls := decls ++ ctx.openDecls }

/-- `openModel` opens the selected RAM namespace alongside the shared word types.
This lets a block refer to its own `flag` and `test` without qualifying their names. -/
private meta def openModel (model : Name) (ctx : Core.Context) : Core.Context :=
  openWordTypes { ctx with openDecls := .simple model [] :: ctx.openDecls }

/-- `delabOp` prints operation names such as `BinOp.add` in the short form that Lean's
generated pretty-printers recognize. This lets Lean display a query as `dst ←ᵣ x + y`
even when the caller has not opened `WordRAM`. -/
meta def delabOp : Delab :=
  withTheReader Core.Context openWordTypes delabApp

set_option hygiene false in
/-- `declare_ram_notation` installs the shared instruction syntax and pretty-printers in the
current RAM namespace. Disabling hygiene for this command lets names such as `binop` resolve
to the constructors of the model that invokes it. -/
scoped macro (name := declareRAMNotation) "declare_ram_notation" : command =>
  `(
    attribute [scoped app_delab binop, scoped app_delab unop, scoped app_delab test]
      Algolean.Algorithms.WordRAM.Internal.delabOp
    /-- `x =ᵣ y` tests whether registers `x` and `y` contain the same word. -/
    scoped notation:50 x:51 " =ᵣ " y:51 => test CmpOp.eq x y
    /-- `x <ᵣ y` tests whether the unsigned word in `x` is smaller than the one in `y`. -/
    scoped notation:50 x:51 " <ᵣ " y:51 => test CmpOp.ult x y
    /-- `whileₚ op do body` repeats `body` while the existing flag `op` is true.
    The loop reads the flag again after each iteration. -/
    scoped macro "whileₚ " op:term:max " do " body:doSeq : doElem =>
      `(doElem| whileLoop $$op (do $$body))
    /-- `whileₚ op x y do body` compares `x` and `y` using `op` before each iteration.
    The loop stops as soon as the comparison is false. -/
    scoped macro "whileₚ " op:term:max x:term:max y:term:max " do " body:doSeq : doElem =>
      `(doElem| whileCompare $$op $$x $$y (do $$body))
    /-- `dst ←ᵣ x + y` writes the sum of `x` and `y` to `dst` modulo `2 ^ w`. -/
    scoped notation:10 (name := ramAdd) dst:max " ←ᵣ " x:max " + " y:max =>
      binop BinOp.add dst x y
    /-- `dst ←ᵣ x - y` subtracts `y` from `x` and writes the result to `dst` modulo `2 ^ w`. -/
    scoped notation:10 (name := ramSub) dst:max " ←ᵣ " x:max " - " y:max =>
      binop BinOp.sub dst x y
    /-- `inc dst` adds one to `dst`, wrapping to zero on overflow. -/
    scoped notation:10 (name := ramInc) "inc" dst:max =>
      unop UnOp.inc dst
    /-- `dec dst` subtracts one from `dst`, wrapping to the largest word on underflow. -/
    scoped notation:10 (name := ramDec) "dec" dst:max =>
      unop UnOp.dec dst
    /-- `dst ←ᵣ x &&& y` writes the bitwise AND of `x` and `y` to `dst`. -/
    scoped notation:10 (name := ramAnd) dst:max " ←ᵣ " x:max " &&& " y:max =>
      binop BinOp.band dst x y
    /-- `dst ←ᵣ x ||| y` writes the bitwise OR of `x` and `y` to `dst`. -/
    scoped notation:10 (name := ramOr) dst:max " ←ᵣ " x:max " ||| " y:max =>
      binop BinOp.bor dst x y
    /-- `dst ←ᵣ x ^^^ y` writes the bitwise XOR of `x` and `y` to `dst`. -/
    scoped notation:10 (name := ramXor) dst:max " ←ᵣ " x:max " ^^^ " y:max =>
      binop BinOp.bxor dst x y
    /-- `dst ←ᵣ x <<< y` shifts `x` left by the unsigned value of `y` and writes the
    result to `dst`. The shift fills the low bits with zeros. -/
    scoped notation:10 (name := ramShl) dst:max " ←ᵣ " x:max " <<< " y:max =>
      binop BinOp.shl dst x y
    /-- `dst ←ᵣ x >>> y` shifts `x` right by the unsigned value of `y` and writes the
    result to `dst`. The shift fills the high bits with zeros. -/
    scoped notation:10 (name := ramShr) dst:max " ←ᵣ " x:max " >>> " y:max =>
      binop BinOp.shr dst x y
    /-- `dst ←ᵣ ~~~src` flips every bit of the word in `src` and writes the result to `dst`. -/
    scoped notation:10 (name := ramNot) dst:max " ←ᵣ " "~~~" src:max =>
      bnot dst src
    /-- `dst ←ᵣ src` copies the word in register `src` to register `dst`. -/
    scoped notation:10 (name := ramCopy) dst:max " ←ᵣ " src:max =>
      copy dst src
    /-- `dst ←ᵣ imm[value]` writes the constant word `value` to register `dst`. -/
    scoped notation:10 (name := ramSet) dst:max " ←ᵣ " "imm[" value "]" =>
      set dst value
    /-- `dst ←ᵣ mem[addr]` loads the word at the address held in `addr` into `dst`. -/
    scoped notation:10 (name := ramLoad) dst:max " ←ᵣ " "mem[" addr "]" =>
      load dst addr
    /-- `mem[addr] ←ᵣ src` stores the word in `src` at the address held in `addr`. -/
    scoped notation:10 (name := ramStore) "mem[" addr "]" " ←ᵣ " src:max =>
      store addr src
    /-- `nop` consumes one time unit and leaves the machine state unchanged. -/
    scoped notation (name := ramNop) "nop" => nop
    /-- `reset op` clears the flag for `op` and preserves all other flags. -/
    scoped notation (name := ramReset) "reset " op:max => clearFlag op
  )

end Internal

open scoped Internal in
declare_ram_notation

/-- `ramModels` lists the query types that can introduce a RAM block. The parser refers to
`NWordRAM` by name so that deterministic programs can use this module independently. -/
private meta def ramModels : List Name := [``WordRAM, `Algolean.Algorithms.NWordRAM]

/-- `ramModel?` follows abbreviations to find the RAM query type at the head of a block.
The parser needs this information before Lean can elaborate the body. -/
private meta partial def ramModel? (env : Environment) (name : Name) : Option Name := do
  if ramModels.contains name then return name
  let info ← env.find? name
  guard info.hints.isAbbrev
  ramModel? env (← (← info.value?).getLambdaBody.getAppFn.constName?)

/-- `withRAMNotation` reads the block header and enables the selected model's syntax and
`Prog` control flow while parsing the body. It rejects unrelated headers so that a list at
the start of an ordinary Lean `do` block keeps its usual meaning. -/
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

/-- `ramBlock` parses `do [WordRAM w k]` and `do [NWordRAM w k]` with the instruction set,
word width, and register count specified by the header. Its priority lets a recognized RAM
header take precedence over the same `do […]` syntax in the Turing machine scopes. -/
@[term_parser (high + 1)]
meta def ramBlock := leading_parser
  "do " >> "[" >> Parser.termParser >> Parser.withFn withRAMNotation ("]" >> Parser.Term.doSeq)

/-- `annotateInstructions` selects the notation for the current model when several scopes
are open and gives each primitive instruction the type `queryType Unit`. It leaves nested RAM
blocks untouched so that each can specify its own model, word width, and register count. -/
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

/-- `elabRamBlock` resolves the query type once and elaborates the annotated body as a
`Prog queryType Unit` in the model's namespace. It records the model on the resulting expression
so the pretty-printer can recover the block's notation later. -/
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

/-- `delabRamBlock` reads the model recorded by `elabRamBlock` and temporarily restores its
namespace and notation while printing the program. The caller's scope stays unchanged. -/
@[delab mdata.Algolean.Algorithms.WordRAM.ramBlock]
meta def Internal.delabRamBlock : Delab := do
  let .mdata md _ ← SubExpr.getExpr | failure
  let model := md.getName ``ramBlock
  withoutModifyingEnv do
    activateScoped model
    withTheReader Core.Context (Internal.openModel model) <| SubExpr.withMDataExpr delab

end Algolean.Algorithms.WordRAM

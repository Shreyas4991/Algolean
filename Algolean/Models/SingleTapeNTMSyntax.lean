/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Models.SingleTapeNTM
public import Algolean.Models.SingleTapeTMSyntax

/-!
# Notation for nondeterministic single-tape programs

Enable with `open scoped NTMQuery`. A `do [NTMQuery tm]` block fixes the machine for its
instructions, using the same writes, moves, conditions, branches, and loops as TM programs.

`chooseₜ ... orₜ ...` chooses between two indented blocks inside the model. Either block may
contain further choices, branches, or loops. Choices and tape contents remain inside the model;
every instruction returns only unit. The notation adds no instructions or resource costs.
-/

@[expose] public section

namespace Algolean.Algorithms.NTMQuery

/-- Write the symbol under the tape head. -/
scoped notation:10 (name := ntmWrite) "tape" " ←ₜ " symbol => NTMQuery.write symbol

/-- Set the control-state label. -/
scoped notation:10 (name := ntmUpdate) "state" " ←ₜ " label => NTMQuery.update label

/-- Move the tape head in a fixed direction. -/
scoped notation (name := ntmMove) "moveₜ " direction:max => NTMQuery.move direction

/-- Test the head symbol without returning it to Lean. -/
scoped notation:50 "tape" " =ₜ " symbol => TMCondition.tapeIs symbol

/-- Test an optional control-state label without returning it to Lean. -/
scoped notation:50 "state" " =ₜ " label => TMCondition.stateIs label

/-- Negate a machine condition. -/
scoped prefix:40 "notₜ " => TMCondition.not

/-- A machine-controlled branch whose blocks may contain choices. -/
scoped syntax "ifₜ " term " then " doSeq ppDedent(ppLine) "else " doSeq : doElem

scoped macro_rules
  | `(doElem| ifₜ $condition then $yes else $no) =>
    `(doElem| NTMQuery.branch $condition (do $yes) (do $no))

/-- A machine-controlled loop whose body may contain choices. -/
scoped macro "whileₜ " condition:term:max " do " body:doSeq : doElem =>
  `(doElem| NTMQuery.whileLoop $condition (do $body))

/-- Choose between two fixed blocks without returning the choice to Lean. -/
scoped syntax "chooseₜ " doSeq ppDedent(ppLine) "orₜ " doSeq : doElem

scoped macro_rules
  | `(doElem| chooseₜ $left orₜ $right) =>
    `(doElem| NTMQuery.choose (do $left) (do $right))

-- Reuse the existing block parser so opening both scopes does not create two parses of `do […]`.
attribute [scoped term_parser high] TMQuery.tmBlock

open Lean in
private meta partial def annotateInstructions (queryType : Term) (queryScope : Name)
    (stx : Syntax) : MacroM Syntax := do
  if stx.isOfKind ``TMQuery.tmBlock then
    return stx
  if stx.isOfKind choiceKind then
    -- Resolve overlapping TM/NTM notation before elaborating a `do` element. Nested program
    -- blocks keep their own choice of query language.
    if stx.getArgs.any (fun alternative => alternative.isOfKind ``TMQuery.tmBlock) then
      return stx
    if let some alternative := stx.getArgs.find?
        (fun alternative => queryScope.isPrefixOf alternative.getKind) then
      return ← annotateInstructions queryType queryScope alternative
  let stx ← match stx with
    | .node info kind args => do
      let args ← args.mapM (annotateInstructions queryType queryScope)
      pure (.node info kind args)
    | other => pure other
  if [``ntmWrite, ``ntmUpdate, ``ntmMove, `Algolean.Algorithms.TMQuery.tmWrite,
      `Algolean.Algorithms.TMQuery.tmUpdate, `Algolean.Algorithms.TMQuery.tmMove].contains
      stx.getKind then
    let instruction : Term := ⟨stx⟩
    return ← `(($instruction : $queryType Unit))
  return stx

scoped macro_rules (kind := TMQuery.tmBlock)
  | `(do [$queryType:term] $body:doSeq) => do
    let queryScope := match queryType with
      | `($head:ident $_) =>
        if [`TMQuery, `Algolean.Algorithms.TMQuery].contains head.getId.eraseMacroScopes then
          `Algolean.Algorithms.TMQuery
        else `Algolean.Algorithms.NTMQuery
      | _ => `Algolean.Algorithms.NTMQuery
    let body : Lean.TSyntax ``Lean.Parser.Term.doSeq :=
      ⟨← annotateInstructions queryType queryScope body⟩
    `((do $body : Prog $queryType Unit))

open Lean PrettyPrinter

private meta def unexpandBody (body : Term) : UnexpandM (TSyntax ``Lean.Parser.Term.doSeq) :=
  match body with
  | `(do $body) => pure body
  | _ => `(doSeq| $body:term)

/-- Display a machine branch using its indented notation. -/
@[scoped app_unexpander NTMQuery.branch]
meta def unexpandBranch : Unexpander
  | `($_ $condition $yes $no) => do
    let yes ← unexpandBody yes
    let no ← unexpandBody no
    `(do ifₜ $condition then $yes else $no)
  | _ => throw ()

/-- Display a machine loop using its indented notation. -/
@[scoped app_unexpander NTMQuery.whileLoop]
meta def unexpandWhile : Unexpander
  | `($_ $condition $body) => do
    let body ← unexpandBody body
    `(do whileₜ $condition do $body)
  | _ => throw ()

/-- Display a nondeterministic choice using its two indented blocks. -/
@[scoped app_unexpander NTMQuery.choose]
meta def unexpandChoose : Unexpander
  | `($_ $left $right) => do
    let left ← unexpandBody left
    let right ← unexpandBody right
    `(do chooseₜ $left orₜ $right)
  | _ => throw ()

end Algolean.Algorithms.NTMQuery

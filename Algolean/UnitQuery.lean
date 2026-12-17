/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.QueryModel

/-!
# Instruction lists for queries that return only unit

Structured machine instructions store their bodies as lists. These helpers use the existing
`Prog` representation and let new query languages build structured blocks independently.
-/

@[expose] public section

namespace Algolean.Algorithms.UnitQuery

open Cslib

variable {Q : Type → Type}

/-- Store a fixed program as a list when every query returns only unit. -/
def instructions (unitResult : ∀ {α}, Q α → α = Unit) : Prog Q Unit → List (Q Unit)
  | .pure _ => []
  | .liftBind q next =>
    (unitResult q ▸ q) :: instructions unitResult (next ((unitResult q).symm ▸ ()))

/-- Run an instruction list before a continuation. -/
def assemble : List (Q Unit) → Prog Q α → Prog Q α
  | [], next => next
  | query :: rest, next => .liftBind query (fun _ => assemble rest next)

/-- Extracting a program's instructions and running them preserves sequencing. -/
theorem assemble_instructions_seq (unitResult : ∀ {α}, Q α → α = Unit)
    (program : Prog Q Unit) (next : Prog Q α) :
    assemble (instructions unitResult program) next = (do program; next) := by
  induction program with
  | pure value => cases value; rfl
  | liftBind query rest ih =>
    cases unitResult query
    simp only [instructions, assemble, ← FreeM.bind_eq_bind, FreeM.bind]
    congr 1
    funext u
    cases u
    exact ih ()

/-- Extracting and reconstructing instructions recovers the original program. -/
theorem assemble_instructions (unitResult : ∀ {α}, Q α → α = Unit)
    (program : Prog Q Unit) : assemble (instructions unitResult program) (pure ()) = program := by
  simpa using assemble_instructions_seq unitResult program (pure ())

/-- Appending a continuation commutes with reconstructing an instruction list. -/
theorem assemble_bind (code : List (Q Unit)) (next : Prog Q α) (cont : α → Prog Q β) :
    assemble code next >>= cont = assemble code (next >>= cont) := by
  induction code with
  | nil => rfl
  | cons query rest ih =>
    simp only [assemble, ← FreeM.bind_eq_bind, FreeM.bind]
    congr 1
    funext _
    exact ih

variable {R : Type → Type}

/-- Translating a program before extracting its instructions maps the translation over the list. -/
theorem instructions_mapQueries (source : ∀ {α}, Q α → α = Unit)
    (target : ∀ {α}, R α → α = Unit) (f : ∀ {α}, Q α → R α) (p : Prog Q Unit) :
    instructions target (p.mapQueries f) = (instructions source p).map f := by
  induction p with
  | pure _ => rfl
  | liftBind q next ih =>
    cases source q
    change instructions target (.liftBind (f q) (fun a => Prog.mapQueries (next a) f)) = _
    simp only [instructions, List.map_cons, ih]

/-- Translating an assembled program translates both the stored code and the continuation. -/
theorem mapQueries_assemble (f : ∀ {ι}, Q ι → R ι) (code : List (Q Unit)) (next : Prog Q α) :
    (assemble code next).mapQueries f = assemble (code.map f) (next.mapQueries f) := by
  induction code with
  | nil => rfl
  | cons q _ ih => exact congrArg (fun p => FreeM.liftBind (f q) (fun _ => p)) ih

end Algolean.Algorithms.UnitQuery

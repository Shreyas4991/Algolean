/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Models.SingleTapeNTM
public import Algolean.Models.SingleTapeTM.Computability
public import Algolean.Models.SingleTapeTM.Tape

/-!
# Decisions and resource bounds for nondeterministic query programs

`RunsWithin` requires every branch to finish with clean output and satisfy both resource bounds.
`Accepts` asks whether some branch finishes with the chosen acceptance word. `DecidesWithin`
combines these: one accepting branch is enough, but all branches must halt and fit the bounds.

Time counts existing move instructions and nondeterministic choices. Space counts the input and
every cell reached on the branch. No bound is imposed on the number of branches explored across
different choice sequences; they are alternative runs, not a deterministic search through them.

## Acceptance versus bounds on every branch

Acceptance is existential: a single accepting branch suffices, even if another branch loops
forever. A time bound on the machine is a separate requirement. Under the usual `NTIME`
convention, every branch must halt within the bound; only one branch needs to accept. See
[MIT 18.404, *Recitation 08: P and NP*, p. 2,
Definitions 4--6 and the margin note](https://math.mit.edu/~sipser/18404/rec08-Jiaxu.pdf#page=2).
`RunsWithin` uses this universal requirement, together with clean output and a space bound;
`Accepts` imposes no requirement on the other branches.

For ordinary Turing-machine step counting, an equivalent characterization of `NP` asks for a
machine and a fixed polynomial `p` such that an input belongs to the language exactly when some
branch accepts within `p(n)` steps for inputs of length `n`. Other branches may loop. Adding a
clock that rejects branches exceeding the budget gives a machine for the same language whose
branches all halt in polynomial time, including the clock's overhead. This equivalence concerns
languages and may replace the original machine; it does not give the original machine a bound
on every branch.

Thus a program with one accepting branch and one looping branch can satisfy `Accepts` while
failing `RunsWithin` for every pair of bounds. This does not rule out membership of its language
in `NP`. The predicates here require the supplied program itself to meet the bounds on every
branch; they do not perform a clock transformation.
-/

@[expose] public section

namespace Algolean.Algorithms.NTMQuery

open Cslib Cslib.Turing

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
variable {tm : SingleTapeTM Symbol} [DecidableEq Symbol] [DecidableEq tm.State]

/-- Every sequence of choices finishes with a clean output within the time and space bounds. -/
def RunsWithin (program : Prog (NTMQuery tm) Unit) (time space : ℕ → ℕ) : Prop :=
  ∀ input choices, ∃ output cost final,
    Completes choices program (NTMState.init tm input) cost final ∧
    final.machine.config.BiTape = BiTape.mk₁ output ∧ cost.steps ≤ time input.length ∧
      final.machine.spaceUsed ≤ space input.length

/-- At least one sequence of choices produces the acceptance word on an otherwise blank tape. -/
def Accepts (program : Prog (NTMQuery tm) Unit) (input accept : List Symbol) : Prop :=
  ∃ choices cost final, Completes choices program (NTMState.init tm input) cost final ∧
    final.machine.config.BiTape = BiTape.mk₁ accept

/-- Every branch halts within the bounds; some branch accepts exactly on language members. -/
def DecidesWithin (program : Prog (NTMQuery tm) Unit) (language : Language Symbol)
    (accept : List Symbol) (time space : ℕ → ℕ) : Prop :=
  RunsWithin program time space ∧ ∀ input, Accepts program input accept ↔ input ∈ language

/-- A branch that fits within given resource bounds also fits within larger bounds. -/
theorem RunsWithin.mono {program : Prog (NTMQuery tm) Unit} {time space time' space' : ℕ → ℕ}
    (h : RunsWithin program time space)
    (ht : ∀ n, time n ≤ time' n) (hs : ∀ n, space n ≤ space' n) :
    RunsWithin program time' space' := by
  intro input choices
  obtain ⟨output, cost, final, hc, ho, htime, hspace⟩ := h input choices
  exact ⟨output, cost, final, hc, ho, htime.trans (ht _), hspace.trans (hs _)⟩

/-- A time bound gives a total space bound on every branch after accounting for the input. -/
theorem RunsWithin.space_of_time {program : Prog (NTMQuery tm) Unit} {time space : ℕ → ℕ}
    (h : RunsWithin program time space) :
    RunsWithin program time (fun n => max 1 n + time n) := by
  intro input choices
  obtain ⟨output, cost, final, hc, ho, ht, _⟩ := h input choices
  refine ⟨output, cost, final, hc, ho, ht, ?_⟩
  rw [hc.space_eq]
  change (TMState.init tm input).spaceUsed + cost.cellsAllocated ≤ _
  rw [TMState.spaceUsed_init]
  exact Nat.add_le_add_left (hc.space_le_time.trans ht) _

/-- Lifting a deterministic decider preserves its language, time bound, and total space bound. -/
theorem decidesWithin_ofDeterministic {program : Prog (TMQuery tm) Unit}
    {language : Language Symbol} {accept : List Symbol} {time space : ℕ → ℕ}
    (h : TMQuery.DecidesWithin program language accept time space) :
    DecidesWithin (ofDeterministic program) language accept time space := by
  refine ⟨?_, ?_⟩
  · intro input choices
    obtain ⟨output, cost, final, hc, ho, _, ht, hs⟩ := h input
    exact ⟨output, cost, ⟨final, 0⟩,
      (completes_ofDeterministic_iff choices program _ 0 cost _).mpr ⟨hc, rfl⟩, ho, ht, hs⟩
  · intro input
    obtain ⟨output, cost, final, hc, ho, hcorrect, _, _⟩ := h input
    constructor
    · rintro ⟨choices, otherCost, otherFinal, hother, haccept⟩
      have hsource := ((completes_ofDeterministic_iff choices program _ 0 _ _).mp hother).1
      have hfinal := (hc.unique hsource).2
      rw [← hfinal, ho] at haccept
      exact hcorrect.mp (BiTape.mk₁_injective haccept)
    · intro hmem
      refine ⟨fun _ => false, cost, ⟨final, 0⟩,
        (completes_ofDeterministic_iff _ program _ 0 cost _).mpr ⟨hc, rfl⟩, ?_⟩
      simpa only [hcorrect.mpr hmem] using ho

end Algolean.Algorithms.NTMQuery

namespace Algolean.Algorithms.NTMQuery

open Cslib Cslib.Turing

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- A fixed nondeterministic decider, with time and space bounds applying to every branch. -/
structure Decider (language : Language Symbol) where
  /-- The finite tape alphabet and control labels of the machine. -/
  tm : SingleTapeTM Symbol
  /-- Equality tests on tape symbols. -/
  [symbolDecidableEq : DecidableEq Symbol]
  /-- Equality tests on control labels. -/
  [stateDecidableEq : DecidableEq tm.State]
  /-- One program, fixed independently of the input and its length. -/
  program : Prog (NTMQuery tm) Unit
  /-- A branch accepts by leaving this word on an otherwise blank tape. -/
  accept : List Symbol
  /-- Time allowed on every branch as a function of input length. -/
  timeBound : ℕ → ℕ
  /-- Total tape space allowed on every branch as a function of input length. -/
  spaceBound : ℕ → ℕ
  /-- All branches finish within the bounds, with the required acceptance behavior. -/
  decidesWithin : DecidesWithin program language accept timeBound spaceBound

/-- Package an existing deterministic computation as a nondeterministic decider with no choices. -/
def Decider.ofComputesWithin {tm : SingleTapeTM Symbol} [DecidableEq Symbol]
    [DecidableEq tm.State] {program : Prog (TMQuery tm) Unit}
    {f : List Symbol → List Symbol} {time space : ℕ → ℕ}
    (h : TMQuery.ComputesWithin program f time space)
    (language : Language Symbol) (accept : List Symbol)
    (hcorrect : ∀ input, f input = accept ↔ input ∈ language) : Decider language where
  tm := tm
  program := ofDeterministic program
  accept := accept
  timeBound := time
  spaceBound := space
  decidesWithin := decidesWithin_ofDeterministic (h.consequence (by
    intro input output houtput
    have : output = f input := houtput
    change output = accept ↔ input ∈ language
    rw [this]
    exact hcorrect input))

end Algolean.Algorithms.NTMQuery

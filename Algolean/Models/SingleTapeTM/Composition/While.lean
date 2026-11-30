/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Models.SingleTapeTM.Composition.Sequential

/-!
# While composition of single-tape query procedures

The loop body preserves an invariant. A natural-number measure decreases on every iteration,
which proves termination. A time bound for each iteration gives a bound for the whole loop.
The measure is used only in the proof; the executable loop tests the embedded condition.

## Main definitions and results

* `TMQuery.completes_while_false` describes a loop whose first test is false.
* `TMQuery.Completes.while_step` composes one iteration with the remaining loop.
* `TMQuery.runs_while_false_iff` and `TMQuery.runs_while_step` specify tape and time behavior.
* `Component.whileLoop` constructs a terminating loop with a bound on its total head moves.
-/

@[expose] public section

namespace Algolean.Algorithms.TMQuery

open Cslib Cslib.Turing

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
variable {tm : SingleTapeTM Symbol} [DecidableEq Symbol] [DecidableEq tm.State]

/-- Exiting a loop consumes a test but no machine cost. -/
theorem completes_while_false (condition : TMCondition tm) (body : Prog (TMQuery tm) Unit)
    (s : TMState tm) (h : condition.eval s.config = false) :
    Completes (whileLoop condition body) s 0 s :=
  ⟨1, by simp [execute_while_succ, h]⟩

/-- Compose one loop iteration with the remaining iterations. -/
theorem Completes.while_step {condition : TMCondition tm} {body : Prog (TMQuery tm) Unit}
    {s t u : TMState tm} {a b : TMCost} (h : condition.eval s.config = true)
    (hb : Completes body s a t) (hr : Completes (whileLoop condition body) t b u) :
    Completes (whileLoop condition body) s (a + b) u := by
  obtain ⟨fuel, hfuel⟩ := hb.seq hr
  exact ⟨fuel + 1, by simpa [execute_while_succ, h] using hfuel⟩

/--
When the loop condition is true, a completed run of its body, the remaining loop, and a final
program also proves completion of the loop followed by that final program. The initial condition
test adds fuel use but no head moves or tape storage.
-/
theorem Completes.while_step_seq {condition : TMCondition tm}
    {body next : Prog (TMQuery tm) Unit} {s final : TMState tm} {cost : TMCost}
    (hcondition : condition.eval s.config = true)
    (h : Completes (do body; whileLoop condition body; next) s cost final) :
    Completes (do whileLoop condition body; next) s cost final := by
  obtain ⟨fuel, h⟩ := h
  refine ⟨fuel + 1, ?_⟩
  simpa [FuelExecMonad.execute_bind, execute_while_succ, hcondition,
    bind_assoc, Option.bind_assoc, add_assoc] using h


/-- An initially false loop preserves tape, head, and control state. -/
theorem runs_while_false (condition : TMCondition tm) (body : Prog (TMQuery tm) Unit)
    (s : TMState tm) (h : condition.eval s.config = false) :
    Runs (whileLoop condition body) s s.config.BiTape s.headPos 0 :=
  ⟨0, s, completes_while_false _ _ _ h, by cases s.config; rfl, rfl, rfl⟩

/-- A loop whose first test is false has exactly the unchanged tape, head, and zero move cost. -/
@[simp] theorem runs_while_false_iff (condition : TMCondition tm) (body : Prog (TMQuery tm) Unit)
    (s : TMState tm) (output : BiTape Symbol) (pos : ℤ) (time : ℕ)
    (h : condition.eval s.config = false) :
    Runs (whileLoop condition body) s output pos time ↔
      output = s.config.BiTape ∧ pos = s.headPos ∧ time = 0 := by
  constructor
  · rintro ⟨cost, t, hc, ht, hp, hm⟩
    have := hc.unique (completes_while_false condition body s h)
    grind
  · rintro ⟨rfl, rfl, rfl⟩
    exact runs_while_false condition body s h

/-- Lift a composed iteration contract to the loop it implements. -/
theorem runs_while_step {condition : TMCondition tm} {body : Prog (TMQuery tm) Unit}
    {s : TMState tm} {outputTape : BiTape Symbol} {pos : ℤ} {time : ℕ}
    (h : condition.eval s.config = true)
    (hr : Runs (do body; whileLoop condition body) s outputTape pos time) :
    Runs (whileLoop condition body) s outputTape pos time := by
  obtain ⟨cost, final, ⟨fuel, hfuel⟩, hc, hp, ht⟩ := hr
  exact ⟨cost, final, ⟨fuel + 1, by simpa [execute_while_succ, h] using hfuel⟩, hc, hp, ht⟩


/-- One loop iteration can be followed by the remaining loop and a final program. -/
theorem Runs.while_step_seq {condition : TMCondition tm}
    {body next : Prog (TMQuery tm) Unit} {s : TMState tm}
    {output : BiTape Symbol} {pos : ℤ} {time : ℕ}
    (hcondition : condition.eval s.config = true)
    (h : Runs (do body; whileLoop condition body; next) s output pos time) :
    Runs (do whileLoop condition body; next) s output pos time := by
  obtain ⟨cost, final, hc, ht, hp, hs⟩ := h
  exact ⟨cost, final, hc.while_step_seq hcondition, ht, hp, hs⟩


end TMQuery

end Algolean.Algorithms

namespace Algolean.Algorithms.Component

open Cslib.Turing TMQuery
open scoped TMQuery

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
variable {tm : SingleTapeTM Symbol} [DecidableEq Symbol] [DecidableEq tm.State]

/-- Build a verified loop whose body preserves an invariant and decreases a natural-number measure.
The initial measure bounds the number of iterations. Multiplying it by the time bound for one
iteration bounds the total time. The measure and bound are used only in the proof. -/
@[simps program]
def whileLoop {ι : Type} (condition : TMCondition tm) (invariant : ι → TMState tm → Prop)
    (rank : TMState tm → ℕ) (bound : ι → ℕ)
    (body : Component tm
      (fun i s => invariant i s ∧ condition.eval s.config = true)
      (fun i s cost final => invariant i final ∧ rank final < rank s ∧ cost.steps ≤ bound i)) :
    Component tm invariant (fun i s cost final => invariant i final ∧
      condition.eval final.config = false ∧ cost.steps ≤ rank s * bound i) where
  program := do [TMQuery tm]
    whileₜ condition do
      body.program
  correct i s hs := by
    generalize hn : rank s = n
    induction n using Nat.strong_induction_on generalizing s with
    | ind n ih =>
      by_cases htest : condition.eval s.config = true
      · obtain ⟨a, t, hb, ht, hlt, ha⟩ := body.correct i s ⟨hs, htest⟩
        obtain ⟨b, u, hr, hu, hfalse, hbound⟩ := ih (rank t) (by lia) t ht rfl
        refine ⟨a + b, u, Completes.while_step htest hb hr, hu, hfalse, ?_⟩
        calc
          (a + b).steps ≤ bound i + rank t * bound i := by simpa using Nat.add_le_add ha hbound
          _ = (rank t + 1) * bound i := by ring
          _ ≤ n * bound i := Nat.mul_le_mul_right _ (by lia)
      · exact ⟨0, s, completes_while_false _ _ _ (by simpa using htest), hs,
          by simpa using htest, by simp⟩

end Algolean.Algorithms.Component

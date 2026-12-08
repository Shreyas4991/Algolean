/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Complexity.Classes.SingleTapeNTM.NTIME
public import Algolean.Complexity.Classes.SingleTapeTM.P

/-!
# Nondeterministic polynomial time

`SingleTapeNTM.NP` contains languages decided by one fixed nondeterministic single-tape query
program whose every branch halts within a natural-coefficient polynomial in the input length.
An input is accepted exactly when some branch leaves the fixed acceptance word on a clean tape.
Time counts head moves and nondeterministic choices, as in `SingleTapeNTM.NTIME`.

`mem_NP_iff_exists_NTIME` characterizes this class as the union of `NTIME` over polynomial bounds.
The constant factor and additive constant in `NTIME` can be absorbed into the polynomial.
-/

@[expose] public section

namespace Algolean.Algorithms.SingleTapeNTM

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Languages decided by a fixed nondeterministic program in polynomial time on every branch. -/
def NP [_symbols : Nontrivial Symbol] : Set (Language Symbol) :=
  {L | ∃ (decider : NTMQuery.Decider L) (poly : Polynomial ℕ),
    ∀ n, decider.timeBound n ≤ poly.eval n}

/-- Nondeterministic polynomial time is the union of `NTIME` over polynomial bounds. -/
theorem mem_NP_iff_exists_NTIME [Nontrivial Symbol] {L : Language Symbol} :
    L ∈ NP ↔ ∃ poly : Polynomial ℕ, L ∈ NTIME poly.eval := by
  constructor
  · rintro ⟨decider, poly, hbound⟩
    refine ⟨poly, decider, 1, fun n => ?_⟩
    simpa using (hbound n).trans (Nat.le_add_right (poly.eval n) 1)
  · rintro ⟨poly, decider, C, hbound⟩
    refine ⟨decider, Polynomial.C C * poly + Polynomial.C C, fun n => ?_⟩
    simpa using hbound n

/-- A polynomial bound on nondeterministic time suffices for membership in `NP`. -/
theorem NTIME_subset_NP [Nontrivial Symbol] (poly : Polynomial ℕ) :
    NTIME (Symbol := Symbol) poly.eval ⊆ NP :=
  fun _ h => mem_NP_iff_exists_NTIME.mpr ⟨poly, h⟩

/-- A deterministic polynomial-time decider is also a nondeterministic polynomial-time decider. -/
theorem P_subset_NP [Nontrivial Symbol] : P (Symbol := Symbol) ⊆ NP := by
  intro L hL
  obtain ⟨poly, hpoly⟩ := mem_P_iff_exists_DTIME.mp hL
  exact NTIME_subset_NP poly (DTIME_subset_NTIME poly.eval hpoly)

end Algolean.Algorithms.SingleTapeNTM

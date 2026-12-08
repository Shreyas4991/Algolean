/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Complexity.Classes.SingleTapeTM.DSPACE
public import Algolean.Complexity.Classes.SingleTapeNTM.NTIME

/-!
# Nondeterministic single-tape space classes

`NSPACE space` contains languages decided by one fixed nondeterministic query program using
at most `C * space(n) + C` total tape cells on every branch. Every branch must halt, but its
running time has no growth restriction. Some branch accepts exactly on inputs in the language.

As in `DSPACE`, space includes the input and every cell reached, even if subsequently erased.
Different branches have separate tape histories; their space is not added together.
-/

@[expose] public section

namespace Algolean.Algorithms.SingleTapeNTM

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Languages with a fixed nondeterministic decider whose branches all fit the space bound. -/
def NSPACE [_symbols : Nontrivial Symbol] (space : ℕ → ℕ) : Set (Language Symbol) :=
  {L | ∃ (decider : NTMQuery.Decider L) (C : ℕ),
    ∀ n, decider.spaceBound n ≤ C * space n + C}

/-- A decider that fits within a space bound also fits within any larger bound. -/
theorem NSPACE.mono [Nontrivial Symbol] {space space' : ℕ → ℕ}
    (hle : ∀ n, space n ≤ space' n) : NSPACE (Symbol := Symbol) space ⊆ NSPACE space' := by
  rintro _ ⟨decider, C, hbound⟩
  exact ⟨decider, C, fun n => (hbound n).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left C (hle n)) C)⟩

/-- A deterministic decider needs no additional space when viewed as a nondeterministic decider. -/
theorem DSPACE_subset_NSPACE [Nontrivial Symbol] (space : ℕ → ℕ) :
    DSPACE (Symbol := Symbol) space ⊆ NSPACE space := by
  rintro language ⟨f, accept, ⟨computer, C, hbound⟩, hcorrect⟩
  let := computer.symbolDecidableEq
  let := computer.stateDecidableEq
  exact ⟨NTMQuery.Decider.ofComputesWithin computer.computesWithinSpace language accept hcorrect,
    C, hbound⟩

/-- A bound on every branch's time also bounds its total space after including the input. -/
theorem NTIME_subset_NSPACE [Nontrivial Symbol] (time : ℕ → ℕ) :
    NTIME (Symbol := Symbol) time ⊆ NSPACE (fun n => max 1 n + time n) := by
  rintro language ⟨decider, C, hbound⟩
  let := decider.symbolDecidableEq
  let := decider.stateDecidableEq
  let spaceDecider : NTMQuery.Decider language := {
    decider with
    spaceBound := fun n => max 1 n + decider.timeBound n
    decidesWithin := ⟨decider.decidesWithin.1.space_of_time, decider.decidesWithin.2⟩ }
  refine ⟨spaceDecider, C + 1, ?_⟩
  intro n
  change max 1 n + decider.timeBound n ≤ (C + 1) * (max 1 n + time n) + (C + 1)
  have := hbound n
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  omega

end Algolean.Algorithms.SingleTapeNTM

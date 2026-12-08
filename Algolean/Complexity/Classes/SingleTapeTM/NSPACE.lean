/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Complexity.Classes.SingleTapeNTM.NSPACE
public import Algolean.Complexity.Classes.SingleTapeTM.NTIME

/-!
# Nondeterministic single-tape space classes

`NSPACE space` contains languages decided by one fixed nondeterministic query program using
at most `C * space(n) + C` total tape cells on every branch. Every branch must halt, but its
running time has no growth restriction. Some branch accepts exactly on inputs in the language.

As in `DSPACE`, space includes the input and every cell reached, even if subsequently erased.
Different branches have separate tape histories; their space is not added together.

These names are retained for compatibility. The definitions live in `SingleTapeNTM`.
-/

@[expose] public section

namespace Algolean.Algorithms

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Languages with a fixed nondeterministic decider whose branches all fit the space bound. -/
abbrev NSPACE [_symbols : Nontrivial Symbol] (space : ℕ → ℕ) : Set (Language Symbol) :=
  SingleTapeNTM.NSPACE space

/-- A decider that fits within a space bound also fits within any larger bound. -/
theorem NSPACE.mono [Nontrivial Symbol] {space space' : ℕ → ℕ}
    (hle : ∀ n, space n ≤ space' n) : NSPACE (Symbol := Symbol) space ⊆ NSPACE space' :=
  SingleTapeNTM.NSPACE.mono hle

/-- A deterministic decider needs no additional space when viewed as a nondeterministic decider. -/
theorem DSPACE_subset_NSPACE [Nontrivial Symbol] (space : ℕ → ℕ) :
    DSPACE (Symbol := Symbol) space ⊆ NSPACE space :=
  SingleTapeNTM.DSPACE_subset_NSPACE space

/-- A bound on every branch's time also bounds its total space after including the input. -/
theorem NTIME_subset_NSPACE [Nontrivial Symbol] (time : ℕ → ℕ) :
    NTIME (Symbol := Symbol) time ⊆ NSPACE (fun n => max 1 n + time n) :=
  SingleTapeNTM.NTIME_subset_NSPACE time

end Algolean.Algorithms

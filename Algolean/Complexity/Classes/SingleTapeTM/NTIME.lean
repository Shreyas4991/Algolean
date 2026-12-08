/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Complexity.Classes.SingleTapeNTM.NTIME

/-!
# Nondeterministic single-tape time classes

`NTIME time` contains languages decided by one fixed nondeterministic query program. Every
branch must halt in at most `C * time(n) + C` time, for a constant `C` independent of the input.
An input belongs to the language exactly when some branch produces the acceptance word.
Move instructions and choices cost one unit of time. Outputs use the existing clean-word
convention, and the input and tape use the same fixed finite alphabet.

These names are retained for compatibility. The definitions live in `SingleTapeNTM`.
-/

@[expose] public section

namespace Algolean.Algorithms

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Languages with a fixed nondeterministic decider whose every branch fits the time bound. -/
abbrev NTIME [_symbols : Nontrivial Symbol] (time : ℕ → ℕ) : Set (Language Symbol) :=
  SingleTapeNTM.NTIME time

/-- A decider that fits within a time bound also fits within any larger bound. -/
theorem NTIME.mono [Nontrivial Symbol] {time time' : ℕ → ℕ}
    (hle : ∀ n, time n ≤ time' n) : NTIME (Symbol := Symbol) time ⊆ NTIME time' :=
  SingleTapeNTM.NTIME.mono hle

/-- A deterministic decider is a nondeterministic decider with no choices to make. -/
theorem DTIME_subset_NTIME [Nontrivial Symbol] (time : ℕ → ℕ) :
    DTIME (Symbol := Symbol) time ⊆ NTIME time :=
  SingleTapeNTM.DTIME_subset_NTIME time

end Algolean.Algorithms

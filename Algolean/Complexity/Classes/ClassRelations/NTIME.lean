/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Complexity.Classes.ClassRelations.Certificates
public import Algolean.Complexity.Classes.SingleTapeNTM.NTIME
public import Algolean.Complexity.Classes.SingleTapeTM.NTIME

/-!
# Certificate and machine definitions of nondeterministic time

A deterministic verifier reads one certificate bit where the corresponding nondeterministic
machine makes a choice. The translations in `ClassRelations.Certificates` preserve the output,
time, and physical tape space of each completed run in both directions. Consequently the two
`NTIME` classes contain exactly the same languages for every time bound.
-/

@[expose] public section

namespace Algolean.Algorithms.ClassRelations

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol] [Nontrivial Symbol]

/-- The two single-tape `NTIME` classes contain exactly the same languages at every time bound. -/
theorem NTIME_eq_singleTapeNTM (time : ℕ → ℕ) :
    NTIME (Symbol := Symbol) time = SingleTapeNTM.NTIME time := by
  ext language
  constructor
  · rintro ⟨verifier, C, hbound⟩
    exact ⟨verifierToDecider verifier, C, hbound⟩
  · rintro ⟨decider, C, hbound⟩
    exact ⟨deciderToVerifier decider, C, hbound⟩

/-- Language membership is equivalent under the two single-tape `NTIME` names. -/
theorem mem_NTIME_iff_singleTapeNTM {L : Language Symbol} {time : ℕ → ℕ} :
    L ∈ NTIME time ↔ L ∈ SingleTapeNTM.NTIME time := by
  rw [NTIME_eq_singleTapeNTM]

end Algolean.Algorithms.ClassRelations

/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Complexity.Classes.ClassRelations.Certificates
public import Algolean.Complexity.Classes.SingleTapeNTM.NSPACE
public import Algolean.Complexity.Classes.SingleTapeTM.NSPACE

/-!
# Certificate and machine definitions of nondeterministic space

A deterministic verifier reads one certificate bit where the corresponding nondeterministic
machine makes a choice. The translations in `ClassRelations.Certificates` preserve the output,
time, and physical tape space of each completed run in both directions. Consequently the two
`NSPACE` classes contain exactly the same languages for every space bound.
-/

@[expose] public section

namespace Algolean.Algorithms.ClassRelations

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol] [Nontrivial Symbol]

/-- The two single-tape `NSPACE` classes contain exactly the same languages at every space bound. -/
theorem NSPACE_eq_singleTapeNTM (space : ℕ → ℕ) :
    NSPACE (Symbol := Symbol) space = SingleTapeNTM.NSPACE space := by
  ext language
  constructor
  · rintro ⟨verifier, C, hbound⟩
    exact ⟨verifierToDecider verifier, C, hbound⟩
  · rintro ⟨decider, C, hbound⟩
    exact ⟨deciderToVerifier decider, C, hbound⟩

/-- Language membership is equivalent under the two single-tape `NSPACE` names. -/
theorem mem_NSPACE_iff_singleTapeNTM {L : Language Symbol} {space : ℕ → ℕ} :
    L ∈ NSPACE space ↔ L ∈ SingleTapeNTM.NSPACE space := by
  rw [NSPACE_eq_singleTapeNTM]

end Algolean.Algorithms.ClassRelations

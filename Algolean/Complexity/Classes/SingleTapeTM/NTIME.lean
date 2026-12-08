/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Complexity.Classes.SingleTapeTM.DTIME
public import Algolean.Models.SingleTapeTM.Certificates.Solves

/-!
# Time classes defined by certificate verification

`NTIME time` contains languages with a fixed deterministic verifier reading a one-way
certificate stream. Every certificate is checked in at most `C * time(n) + C` time, where `n`
is the input length. Membership means that some certificate is accepted. Moves and certificate
reads each cost one time unit. The certificate is supplied separately from the physical tape.

The verifier uses the certificate-access convention explained in
`Models.SingleTapeTM.Certificates`. Its equality with the machine-based
`SingleTapeNTM.NTIME` is proved in `Classes.ClassRelations.NTIME`.
-/

@[expose] public section

namespace Algolean.Algorithms

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Languages with a fixed certificate verifier whose every certificate check fits the time bound.
-/
def NTIME [_symbols : Nontrivial Symbol] (time : ℕ → ℕ) : Set (Language Symbol) :=
  {L | ∃ (verifier : CertificateQuery.Verifier L) (C : ℕ),
    ∀ n, verifier.timeBound n ≤ C * time n + C}

/-- A verifier that fits within a time bound also fits within any larger bound. -/
theorem NTIME.mono [Nontrivial Symbol] {time time' : ℕ → ℕ}
    (hle : ∀ n, time n ≤ time' n) : NTIME (Symbol := Symbol) time ⊆ NTIME time' := by
  rintro _ ⟨verifier, C, hbound⟩
  exact ⟨verifier, C, fun n => (hbound n).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left C (hle n)) C)⟩

/-- A deterministic decider is a certificate verifier that ignores its certificate. -/
theorem DTIME_subset_NTIME [Nontrivial Symbol] (time : ℕ → ℕ) :
    DTIME (Symbol := Symbol) time ⊆ NTIME time := by
  rintro language ⟨f, accept, ⟨computer, C, hbound⟩, hcorrect⟩
  let := computer.symbolDecidableEq
  let := computer.stateDecidableEq
  exact ⟨CertificateQuery.Verifier.ofComputesWithin
    computer.computesWithin language accept hcorrect,
    C, hbound⟩

end Algolean.Algorithms

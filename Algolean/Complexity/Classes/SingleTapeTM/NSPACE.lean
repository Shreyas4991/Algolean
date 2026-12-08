/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Complexity.Classes.SingleTapeTM.DSPACE
public import Algolean.Complexity.Classes.SingleTapeTM.NTIME

/-!
# Space classes defined by certificate verification

`NSPACE space` contains languages with a fixed deterministic verifier reading a one-way
certificate stream, using at most `C * space(n) + C` physical tape cells on every certificate.
The certificate stream is read only and its storage is excluded from space. Input cells and
all physical cells reached still count. Every certificate check must terminate; the uniform
time bound has no growth restriction. Some certificate is accepted exactly on language members.

The verifier uses the certificate-access convention explained in
`Models.SingleTapeTM.Certificates`. Its equality with the machine-based
`SingleTapeNTM.NSPACE` is proved in `Classes.ClassRelations.NSPACE`.
-/

@[expose] public section

namespace Algolean.Algorithms

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- Languages with a fixed certificate verifier whose certificate checks all fit the space bound. -/
def NSPACE [Nontrivial Symbol] (space : ℕ → ℕ) : Set (Language Symbol) :=
  {L | ∃ (verifier : CertificateQuery.Verifier L) (C : ℕ),
    ∀ n, verifier.spaceBound n ≤ C * space n + C}

/-- A verifier that fits within a space bound also fits within any larger bound. -/
theorem NSPACE.mono [Nontrivial Symbol] {space space' : ℕ → ℕ}
    (hle : ∀ n, space n ≤ space' n) : NSPACE (Symbol := Symbol) space ⊆ NSPACE space' := by
  rintro _ ⟨verifier, C, hbound⟩
  exact ⟨verifier, C, fun n => (hbound n).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left C (hle n)) C)⟩

/-- A deterministic verifier needs no additional space when viewed as a certificate verifier. -/
theorem DSPACE_subset_NSPACE [Nontrivial Symbol] (space : ℕ → ℕ) :
    DSPACE (Symbol := Symbol) space ⊆ NSPACE space := by
  rintro language ⟨f, accept, ⟨computer, C, hbound⟩, hcorrect⟩
  let := computer.symbolDecidableEq
  let := computer.stateDecidableEq
  exact ⟨CertificateQuery.Verifier.ofComputesWithin
    computer.computesWithinSpace language accept hcorrect,
    C, hbound⟩

/-- A bound on every certificate check's time also bounds its total space after including the
input. -/
theorem NTIME_subset_NSPACE [Nontrivial Symbol] (time : ℕ → ℕ) :
    NTIME (Symbol := Symbol) time ⊆ NSPACE (fun n => max 1 n + time n) := by
  rintro language ⟨verifier, C, hbound⟩
  let := verifier.symbolDecidableEq
  let := verifier.stateDecidableEq
  let spaceVerifier : CertificateQuery.Verifier language := {
    verifier with
    spaceBound := fun n => max 1 n + verifier.timeBound n
    verifiesWithin := ⟨verifier.verifiesWithin.1.space_of_time, verifier.verifiesWithin.2⟩ }
  refine ⟨spaceVerifier, C + 1, ?_⟩
  intro n
  change max 1 n + verifier.timeBound n ≤ (C + 1) * (max 1 n + time n) + (C + 1)
  have := hbound n
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
  omega

end Algolean.Algorithms

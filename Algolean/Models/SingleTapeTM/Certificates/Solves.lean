/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Models.SingleTapeTM.Certificates
public import Algolean.Models.SingleTapeTM.Computability
public import Algolean.Models.SingleTapeTM.Tape

/-!
# Certificate verifiers and their resource bounds

A verifier is one deterministic program, fixed independently of the input and certificate.
Every supplied certificate stream must lead to a completed clean output within the stored
resource bounds. Language membership means that some certificate makes the verifier produce
its fixed acceptance word. Other certificates may be rejected.

Certificate bits are read once, in order, and each read costs one time unit. Certificate storage
is excluded from space; the input and the entire physical tape history are included. A verifier
with a space bound still has a uniform time bound witnessing termination, with no restriction
on its growth. These conventions match the machine-based classes without storing a potentially
long certificate on the counted tape.
-/

@[expose] public section

namespace Algolean.Algorithms.CertificateQuery

open Cslib Cslib.Turing

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
variable {tm : SingleTapeTM Symbol} [DecidableEq Symbol] [DecidableEq tm.State]

/-- Every certificate stream finishes with a clean output within the time and space bounds. -/
def RunsWithin (program : Prog (CertificateQuery tm) Unit) (time space : ℕ → ℕ) : Prop :=
  ∀ input certificate, ∃ output cost final,
    Completes certificate program (CertificateState.init tm input) cost final ∧
    final.machine.config.BiTape = BiTape.mk₁ output ∧ cost.steps ≤ time input.length ∧
      final.machine.spaceUsed ≤ space input.length

/-- At least one certificate stream produces the acceptance word on an otherwise blank tape. -/
def Accepts (program : Prog (CertificateQuery tm) Unit) (input accept : List Symbol) : Prop :=
  ∃ certificate cost final,
    Completes certificate program (CertificateState.init tm input) cost final ∧
    final.machine.config.BiTape = BiTape.mk₁ accept

/-- A stream verifies membership exactly when some finite certificate does, padded with zeros. -/
theorem accepts_iff_finite_certificate (program : Prog (CertificateQuery tm) Unit)
    (input accept : List Symbol) :
    Accepts program input accept ↔ ∃ word : List Bool, ∃ cost final,
      Completes (fun i => word[i]?.getD false) program (CertificateState.init tm input) cost final ∧
        final.machine.config.BiTape = BiTape.mk₁ accept := by
  constructor
  · rintro ⟨certificate, cost, final, hc, ho⟩
    obtain ⟨word, hword⟩ := hc.finite_certificate
    exact ⟨word, cost, final, hword, ho⟩
  · rintro ⟨word, cost, final, hc, ho⟩
    exact ⟨fun i => word[i]?.getD false, cost, final, hc, ho⟩

/-- Every certificate is checked within the bounds; some certificate verifies language membership.
-/
def VerifiesWithin (program : Prog (CertificateQuery tm) Unit) (language : Language Symbol)
    (accept : List Symbol) (time space : ℕ → ℕ) : Prop :=
  RunsWithin program time space ∧ ∀ input, Accepts program input accept ↔ input ∈ language

/-- A certificate check that fits within given resource bounds also fits within larger bounds. -/
theorem RunsWithin.mono {program : Prog (CertificateQuery tm) Unit}
    {time space time' space' : ℕ → ℕ}
    (h : RunsWithin program time space)
    (ht : ∀ n, time n ≤ time' n) (hs : ∀ n, space n ≤ space' n) :
    RunsWithin program time' space' := by
  intro input certificate
  obtain ⟨output, cost, final, hc, ho, htime, hspace⟩ := h input certificate
  exact ⟨output, cost, final, hc, ho, htime.trans (ht _), hspace.trans (hs _)⟩

/-- A time bound gives a total space bound on every certificate after accounting for the input. -/
theorem RunsWithin.space_of_time {program : Prog (CertificateQuery tm) Unit} {time space : ℕ → ℕ}
    (h : RunsWithin program time space) :
    RunsWithin program time (fun n => max 1 n + time n) := by
  intro input certificate
  obtain ⟨output, cost, final, hc, ho, ht, _⟩ := h input certificate
  refine ⟨output, cost, final, hc, ho, ht, ?_⟩
  rw [hc.space_eq]
  change (TMState.init tm input).spaceUsed + cost.cellsAllocated ≤ _
  rw [TMState.spaceUsed_init]
  exact Nat.add_le_add_left (hc.space_le_time.trans ht) _

/-- Lifting a deterministic decider preserves its language, time bound, and total space bound. -/
theorem verifiesWithin_ofDeterministic {program : Prog (TMQuery tm) Unit}
    {language : Language Symbol} {accept : List Symbol} {time space : ℕ → ℕ}
    (h : TMQuery.DecidesWithin program language accept time space) :
    VerifiesWithin (ofDeterministic program) language accept time space := by
  refine ⟨?_, ?_⟩
  · intro input certificate
    obtain ⟨output, cost, final, hc, ho, _, ht, hs⟩ := h input
    exact ⟨output, cost, ⟨final, 0⟩,
      (completes_ofDeterministic_iff certificate program _ 0 cost _).mpr ⟨hc, rfl⟩, ho, ht, hs⟩
  · intro input
    obtain ⟨output, cost, final, hc, ho, hcorrect, _, _⟩ := h input
    constructor
    · rintro ⟨certificate, otherCost, otherFinal, hother, haccept⟩
      have hsource := ((completes_ofDeterministic_iff certificate program _ 0 _ _).mp hother).1
      have hfinal := (hc.unique hsource).2
      rw [← hfinal, ho] at haccept
      exact hcorrect.mp (BiTape.mk₁_injective haccept)
    · intro hmem
      refine ⟨fun _ => false, cost, ⟨final, 0⟩,
        (completes_ofDeterministic_iff _ program _ 0 cost _).mpr ⟨hc, rfl⟩, ?_⟩
      simpa only [hcorrect.mpr hmem] using ho

end Algolean.Algorithms.CertificateQuery

namespace Algolean.Algorithms.CertificateQuery

open Cslib Cslib.Turing

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- A fixed deterministic certificate verifier, with time and space bounds applying to every
certificate. -/
structure Verifier (language : Language Symbol) where
  /-- The finite tape alphabet and control labels of the machine. -/
  tm : SingleTapeTM Symbol
  /-- Equality tests on tape symbols. -/
  [symbolDecidableEq : DecidableEq Symbol]
  /-- Equality tests on control labels. -/
  [stateDecidableEq : DecidableEq tm.State]
  /-- One program, fixed independently of the input and its length. -/
  program : Prog (CertificateQuery tm) Unit
  /-- A certificate verifies membership by leaving this word on an otherwise blank tape. -/
  accept : List Symbol
  /-- Time allowed on every certificate as a function of input length. -/
  timeBound : ℕ → ℕ
  /-- Total tape space allowed on every certificate as a function of input length. -/
  spaceBound : ℕ → ℕ
  /-- All certificates finish within the bounds, with the required acceptance behavior. -/
  verifiesWithin : VerifiesWithin program language accept timeBound spaceBound

/-- Package an existing deterministic computation as a certificate verifier that ignores its
certificate. -/
def Verifier.ofComputesWithin {tm : SingleTapeTM Symbol} [DecidableEq Symbol]
    [DecidableEq tm.State] {program : Prog (TMQuery tm) Unit}
    {f : List Symbol → List Symbol} {time space : ℕ → ℕ}
    (h : TMQuery.ComputesWithin program f time space)
    (language : Language Symbol) (accept : List Symbol)
    (hcorrect : ∀ input, f input = accept ↔ input ∈ language) : Verifier language where
  tm := tm
  program := ofDeterministic program
  accept := accept
  timeBound := time
  spaceBound := space
  verifiesWithin := verifiesWithin_ofDeterministic (h.consequence (by
    intro input output houtput
    have : output = f input := houtput
    change output = accept ↔ input ∈ language
    rw [this]
    exact hcorrect input))

end Algolean.Algorithms.CertificateQuery

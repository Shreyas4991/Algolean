/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Models.SingleTapeTM.Certificates.Solves
public import Algolean.Models.SingleTapeNTM.Solves

/-!
# Translating certificate verification and nondeterministic computation

A deterministic verifier reads its certificate in order. Replacing each read with a binary
choice gives a nondeterministic program with the same completed runs and resource costs.
Conversely, a certificate records which alternative to take at each choice. The translations
also preserve nested conditionals and loops; the certificate never becomes part of the counted
tape. These results connect the two models without identifying their definitions.
-/

@[expose] public section

namespace Algolean.Algorithms.ClassRelations

open Cslib Cslib.Turing

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
variable {tm : SingleTapeTM Symbol}

/-- Replace certificate reads, including those in nested blocks, by nondeterministic choices. -/
def toNTMQuery : CertificateQuery tm α → NTMQuery tm α
  | .write symbol => .write symbol
  | .update label => .update label
  | .move direction => .move direction
  | .branchCode condition yes no =>
    .branchCode condition (yes.map toNTMQuery) (no.map toNTMQuery)
  | .whileCode condition body => .whileCode condition (body.map toNTMQuery)
  | .readCode yes no => .chooseCode (yes.map toNTMQuery) (no.map toNTMQuery)

/-- Resolve each nondeterministic choice by consuming the next certificate bit. -/
def toCertificateQuery : NTMQuery tm α → CertificateQuery tm α
  | .write symbol => .write symbol
  | .update label => .update label
  | .move direction => .move direction
  | .branchCode condition yes no =>
    .branchCode condition (yes.map toCertificateQuery) (no.map toCertificateQuery)
  | .whileCode condition body => .whileCode condition (body.map toCertificateQuery)
  | .chooseCode yes no => .readCode (yes.map toCertificateQuery) (no.map toCertificateQuery)

@[simp] theorem toCertificateQuery_toNTMQuery (query : CertificateQuery tm α) :
    toCertificateQuery (toNTMQuery query) = query := by
  induction query using CertificateQuery.rec
    (motive_2 := fun code => (code.map toNTMQuery).map toCertificateQuery = code)
  all_goals simp_all only [toNTMQuery, toCertificateQuery, List.map_nil, List.map_cons]

@[simp] theorem toNTMQuery_toCertificateQuery (query : NTMQuery tm α) :
    toNTMQuery (toCertificateQuery query) = query := by
  induction query using NTMQuery.rec
    (motive_2 := fun code => (code.map toCertificateQuery).map toNTMQuery = code)
  all_goals simp_all only [toNTMQuery, toCertificateQuery, List.map_nil, List.map_cons]

/-- Translate a whole verifier, keeping its fixed program structure. -/
def toNTM (program : Prog (CertificateQuery tm) α) : Prog (NTMQuery tm) α :=
  program.liftM (fun query => FreeM.lift (toNTMQuery query))

/-- Translate a whole nondeterministic program into a deterministic certificate verifier. -/
def toCertificate (program : Prog (NTMQuery tm) α) : Prog (CertificateQuery tm) α :=
  program.liftM (fun query => FreeM.lift (toCertificateQuery query))

@[simp] theorem toNTM_toCertificate (program : Prog (NTMQuery tm) α) :
    toNTM (toCertificate program) = program := by
  induction program with
  | pure a => rfl
  | liftBind query next ih =>
    change FreeM.liftBind (toNTMQuery (toCertificateQuery query)) _ = _
    rw [toNTMQuery_toCertificateQuery]
    congr 1
    funext a
    exact ih a

@[simp] theorem toCertificate_toNTM (program : Prog (CertificateQuery tm) α) :
    toCertificate (toNTM program) = program := by
  induction program with
  | pure a => rfl
  | liftBind query next ih =>
    change FreeM.liftBind (toCertificateQuery (toNTMQuery query)) _ = _
    rw [toCertificateQuery_toNTMQuery]
    congr 1
    funext a
    exact ih a

private theorem toNTM_bind (program : Prog (CertificateQuery tm) α)
    (next : α → Prog (CertificateQuery tm) β) :
    toNTM (program >>= next) = (toNTM program >>= fun a => toNTM (next a)) := by
  simp [toNTM]

private theorem toNTM_assemble (code : List (CertificateQuery tm Unit))
    (next : Prog (CertificateQuery tm) α) :
    toNTM (UnitQuery.assemble code next) =
      UnitQuery.assemble (code.map toNTMQuery) (toNTM next) := by
  induction code with
  | nil => rfl
  | cons query rest ih =>
    change FreeM.liftBind (toNTMQuery query) _ = _
    simp only [List.map_cons, UnitQuery.assemble]
    congr 1
    funext a
    exact ih

/-- Preserve the physical tape and interpret the certificate head as the choice index. -/
def toNTMState (s : CertificateState tm) : NTMState tm := ⟨s.machine, s.certificateIndex⟩

/-- Preserve the physical tape and interpret the choice index as the certificate head. -/
def toCertificateState (s : NTMState tm) : CertificateState tm := ⟨s.machine, s.choiceIndex⟩

@[simp] theorem toNTMState_toCertificateState (s : NTMState tm) :
    toNTMState (toCertificateState s) = s := rfl

@[simp] theorem toCertificateState_toNTMState (s : CertificateState tm) :
    toCertificateState (toNTMState s) = s := rfl

variable [DecidableEq Symbol] [DecidableEq tm.State]

private theorem step_toNTM (bits : ℕ → Bool) (query : CertificateQuery tm α)
    (next : α → Prog (CertificateQuery tm) β) (s : CertificateState tm) :
    NTMQuery.step bits (toNTMQuery query) (fun a => toNTM (next a)) (toNTMState s) =
      let pending := CertificateQuery.step bits query next s
      ⟨pending.cost, toNTMState pending.machine, toNTM pending.program⟩ := by
  cases query with
  | write symbol =>
    simp only [toNTMQuery, NTMQuery.step, CertificateQuery.step,
      NTMQuery.primitiveStep, CertificateQuery.primitiveStep, TMQuery.step, toNTMState]
  | update label =>
    simp only [toNTMQuery, NTMQuery.step, CertificateQuery.step,
      NTMQuery.primitiveStep, CertificateQuery.primitiveStep, TMQuery.step, toNTMState]
  | move direction =>
    cases direction <;> simp only [toNTMQuery, NTMQuery.step, CertificateQuery.step,
      NTMQuery.primitiveStep, CertificateQuery.primitiveStep, TMQuery.step, toNTMState] <;> rfl
  | branchCode condition yes no =>
    simp only [toNTMQuery, NTMQuery.step, CertificateQuery.step, toNTMState]
    split <;> simp_all [toNTM_assemble]
  | whileCode condition body =>
    by_cases h : condition.eval s.machine.config
    · simp only [toNTMQuery, NTMQuery.step, CertificateQuery.step, toNTMState, h, ite_true]
      rw [toNTM_assemble, toNTM_bind]
      simp only [toNTM, FreeM.liftM_lift, toNTMQuery]
    · simp [toNTMQuery, NTMQuery.step, CertificateQuery.step, toNTMState, h]
  | readCode yes no =>
    simp only [toNTMQuery, NTMQuery.step, CertificateQuery.step, toNTMState]
    split <;> simp_all [toNTM_assemble]

/-- Matching certificate bits and branch choices preserve execution, fuel, and exact costs. -/
theorem execute_toNTM (bits : ℕ → Bool) (fuel : ℕ)
    (program : Prog (CertificateQuery tm) α) (s : CertificateState tm) :
    NTMQuery.execute bits fuel (toNTM program) (toNTMState s) =
      (CertificateQuery.execute bits fuel program s).map (fun (result, final) =>
        (result, ⟨toNTMState final.machine, final.fuel⟩)) := by
  induction fuel generalizing program s with
  | zero =>
    cases program with
    | pure a => rfl
    | liftBind query next => rfl
  | succ fuel ih =>
    cases program with
    | pure a => rfl
    | liftBind query next =>
      change NTMQuery.execute bits (fuel + 1)
        (.liftBind (toNTMQuery query) (fun a => toNTM (next a))) (toNTMState s) = _
      simp only [NTMQuery.execute, CertificateQuery.execute,
        FuelExecMonad.execute_liftBind_succ, NTMQuery.interpreter,
        CertificateQuery.interpreter, step_toNTM]
      have hrun := ih (CertificateQuery.step bits query next s).program
        (CertificateQuery.step bits query next s).machine
      dsimp only [NTMQuery.execute, NTMQuery.model, NTMQuery.interpreter,
        CertificateQuery.execute, CertificateQuery.model, CertificateQuery.interpreter] at hrun
      rw [hrun]
      change ((CertificateQuery.execute bits fuel
        (CertificateQuery.step bits query next s).program
        (CertificateQuery.step bits query next s).machine).map _).bind _ =
        ((CertificateQuery.execute bits fuel (CertificateQuery.step bits query next s).program
          (CertificateQuery.step bits query next s).machine).bind _).map _
      cases CertificateQuery.execute bits fuel (CertificateQuery.step bits query next s).program
        (CertificateQuery.step bits query next s).machine <;> rfl

/-- Completed certificate checks correspond exactly to branches with the same output and costs. -/
theorem completes_toNTM_iff (bits : ℕ → Bool) (program : Prog (CertificateQuery tm) Unit)
    (s final : CertificateState tm) (cost : TMCost) :
    NTMQuery.Completes bits (toNTM program) (toNTMState s) cost (toNTMState final) ↔
      CertificateQuery.Completes bits program s cost final := by
  constructor
  · rintro ⟨fuel, h⟩
    rw [execute_toNTM] at h
    cases hr : CertificateQuery.execute bits fuel program s with
    | none => simp [hr] at h
    | some pair =>
      rcases pair with ⟨result, ⟨⟨machine, index⟩, remaining⟩⟩
      cases final with | mk finalMachine finalIndex =>
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq,
          FuelExecState.mk.injEq, toNTMState, NTMState.mk.injEq] at h
        rcases h with ⟨rfl, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨fuel, hr⟩
  · rintro ⟨fuel, h⟩
    exact ⟨fuel, by rw [execute_toNTM, h]; rfl⟩

/-- A certificate exists exactly when the translated machine has an accepting branch. -/
theorem accepts_toNTM_iff (program : Prog (CertificateQuery tm) Unit)
    (input accept : List Symbol) :
    NTMQuery.Accepts (toNTM program) input accept ↔
      CertificateQuery.Accepts program input accept := by
  constructor
  · rintro ⟨bits, cost, final, hc, ho⟩
    refine ⟨bits, cost, toCertificateState final, ?_, ho⟩
    apply (completes_toNTM_iff bits program _ _ cost).mp
    simpa [CertificateState.init, toNTMState, toCertificateState, NTMState.init] using hc
  · rintro ⟨bits, cost, final, hc, ho⟩
    refine ⟨bits, cost, toNTMState final, ?_, ho⟩
    exact (completes_toNTM_iff bits program _ _ cost).mpr hc

/-- The translation preserves universal resource bounds and existential acceptance. -/
theorem verifiesWithin_iff_decidesWithin (program : Prog (CertificateQuery tm) Unit)
    (language : Language Symbol) (accept : List Symbol) (time space : ℕ → ℕ) :
    CertificateQuery.VerifiesWithin program language accept time space ↔
      NTMQuery.DecidesWithin (toNTM program) language accept time space := by
  constructor
  · rintro ⟨hrun, hcorrect⟩
    refine ⟨?_, fun input => (accepts_toNTM_iff program input accept).trans (hcorrect input)⟩
    intro input bits
    obtain ⟨output, cost, final, hc, ho, ht, hs⟩ := hrun input bits
    exact ⟨output, cost, toNTMState final,
      (completes_toNTM_iff bits program _ _ cost).mpr hc, ho, ht, hs⟩
  · rintro ⟨hrun, hcorrect⟩
    refine ⟨?_, fun input => (accepts_toNTM_iff program input accept).symm.trans (hcorrect input)⟩
    intro input bits
    obtain ⟨output, cost, final, hc, ho, ht, hs⟩ := hrun input bits
    refine ⟨output, cost, toCertificateState final, ?_, ho, ht, hs⟩
    apply (completes_toNTM_iff bits program _ _ cost).mp
    simpa [CertificateState.init, toNTMState, toCertificateState, NTMState.init] using hc

/-- Replace a verifier's certificate reads with choices, preserving both bound functions. -/
def verifierToDecider {language : Language Symbol}
    (verifier : CertificateQuery.Verifier language) : NTMQuery.Decider language := by
  let := verifier.symbolDecidableEq
  let := verifier.stateDecidableEq
  exact {
    tm := verifier.tm
    program := toNTM verifier.program
    accept := verifier.accept
    timeBound := verifier.timeBound
    spaceBound := verifier.spaceBound
    decidesWithin := (verifiesWithin_iff_decidesWithin _ _ _ _ _).mp verifier.verifiesWithin }

/-- Supply each machine choice from a certificate, preserving both bound functions. -/
def deciderToVerifier {language : Language Symbol}
    (decider : NTMQuery.Decider language) : CertificateQuery.Verifier language := by
  let := decider.symbolDecidableEq
  let := decider.stateDecidableEq
  exact {
    tm := decider.tm
    program := toCertificate decider.program
    accept := decider.accept
    timeBound := decider.timeBound
    spaceBound := decider.spaceBound
    verifiesWithin := (verifiesWithin_iff_decidesWithin _ _ _ _ _).mpr (by
      simpa only [toNTM_toCertificate] using decider.decidesWithin) }

end Algolean.Algorithms.ClassRelations

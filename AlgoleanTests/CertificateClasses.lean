/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Complexity.Classes.ClassRelations.NTIME
public import Algolean.Complexity.Classes.ClassRelations.NSPACE
public import AlgoleanTests.ResourceBounds

/-!
# Deterministic certificate access and class relations

These examples check that certificate reads consume successive bits, cost time without allocating
physical tape cells, and work inside loops. They also check language membership through the
certificate-based definitions and the proved translations to nondeterministic machines.
-/

@[expose] public section

namespace AlgoleanTests.CertificateClasses

open Algolean.Algorithms Cslib Cslib.Turing
open CertificateQuery

/-- Finite control for the certificate-verifier examples. -/
abbrev machine : SingleTapeTM Bool where
  State := Bool
  q₀ := true
  tr _ symbol := (⟨symbol, none⟩, none)

/-- Write a fixed bit without inspecting the certificate. -/
def writeBit (bit : Bool) : Prog (CertificateQuery machine) Unit :=
  FreeM.lift (.write (some bit))

/-- Read one certificate bit and copy it to the physical tape. -/
def copyBit : Prog (CertificateQuery machine) Unit :=
  readCertificate (writeBit true) (writeBit false)

example : (execute (fun _ => true) 2 copyBit (CertificateState.init machine [])).map
    (fun (result, final) =>
      (final.machine.machine.config.BiTape.head, result.tell.steps,
        final.machine.machine.spaceUsed, final.machine.certificateIndex)) =
    some (some true, 1, 1, 1) := rfl

example : (execute (fun _ => false) 2 copyBit (CertificateState.init machine [])).map
    (fun (_, final) => final.machine.machine.config.BiTape.head) =
    some (some false) := rfl

/-- The second read consumes the next bit of the same certificate. -/
def nested : Prog (CertificateQuery machine) Unit :=
  readCertificate copyBit (writeBit true)

example : (execute (fun n => n == 0) 3 nested (CertificateState.init machine [])).map
    (fun (result, final) =>
      (final.machine.machine.config.BiTape.head, result.tell.steps,
        final.machine.certificateIndex)) = some (some false, 2, 2) := rfl

/-- Reads inside a loop use the same advancing certificate head. -/
def moveOrExit : Prog (CertificateQuery machine) Unit :=
  whileLoop (.stateIs (some true))
    (readCertificate (FreeM.lift (.move .Right)) (FreeM.lift (.update false)))

example : (execute (fun n => n == 0) 7 moveOrExit (CertificateState.init machine [])).map
    (fun (result, final) =>
      (result.tell.steps, final.machine.machine.spaceUsed, final.machine.machine.headPos,
        final.machine.machine.config.state, final.machine.certificateIndex)) =
    some (3, 2, 1, some false, 2) := rfl

/-- A deterministic singleton decider is a certificate verifier that needs no certificate bits. -/
theorem singleton_mem_NTIME_zero (word : List Bool) : {word} ∈ NTIME (fun _ => 0) :=
  DTIME_subset_NTIME _ (ResourceBounds.singleton_mem_DTIME_zero word)

example (word : List Bool) : {word} ∈ SingleTapeNTM.NTIME (fun _ => 0) :=
  ClassRelations.mem_NTIME_iff_singleTapeNTM.mp (singleton_mem_NTIME_zero word)

end AlgoleanTests.CertificateClasses

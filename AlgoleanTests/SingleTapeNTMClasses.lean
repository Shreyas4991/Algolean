/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Complexity.Classes.SingleTapeNTM.NP
public import Algolean.Complexity.Classes.SingleTapeNTM.NSPACE

/-!
# Boundary cases for nondeterministic single-tape classes

A deterministic program embeds into the nondeterministic model without spending time on choices.
Singleton languages therefore lie in zero-time `NTIME` and in `NP`. Total-space accounting still
charges the whole input on every branch, so constant-space `NSPACE` is empty.
-/

@[expose] public section

namespace AlgoleanTests.SingleTapeNTMClasses

open Algolean.Algorithms

/-- Leaving the input unchanged decides a singleton without charged moves or choices. -/
theorem singleton_mem_NTIME_zero (word : List Bool) :
    {word} ∈ SingleTapeNTM.NTIME (fun _ => 0) := by
  apply SingleTapeNTM.DTIME_subset_NTIME (fun _ => 0)
  refine ⟨id, word, ⟨TMQuery.TimeComputable.id, 0, ?_⟩, fun _ => Iff.rfl⟩
  intro n
  simp [TMQuery.TimeComputable.id]

/-- The zero polynomial includes computations with no charged time. -/
theorem singleton_mem_NP (word : List Bool) : {word} ∈ SingleTapeNTM.NP := by
  apply SingleTapeNTM.NTIME_subset_NP 0
  simpa using singleton_mem_NTIME_zero word

/-- Nondeterminism cannot avoid charging the cells occupied by arbitrarily long inputs. -/
theorem NSPACE_zero_eq_empty : SingleTapeNTM.NSPACE (Symbol := Bool) (fun _ => 0) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro language ⟨decider, C, hbound⟩
  obtain ⟨output, cost, final, hc, _, _, hs⟩ :=
    decider.decidesWithin.1 (List.replicate (C + 1) true) (fun _ => false)
  have heq : final.machine.spaceUsed =
      (TMState.init decider.tm (List.replicate (C + 1) true)).spaceUsed + cost.cellsAllocated := by
    let := decider.symbolDecidableEq
    let := decider.stateDecidableEq
    exact hc.space_eq
  rw [heq, TMState.spaceUsed_init, List.length_replicate] at hs
  have hb := hbound (C + 1)
  simp only [Nat.mul_zero, zero_add] at hb
  omega

end AlgoleanTests.SingleTapeNTMClasses

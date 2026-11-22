/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.FuelExecMonad

/-!
# Resource properties of fuelled execution

A property that holds for single steps and composes across consecutive runs holds for every
completed run. This proof uses the existing interpreter without changing its execution rules.
-/

@[expose] public section

namespace Algolean.Algorithms.FuelExecMonad

variable {σ α Cost : Type u} {Q : Type u → Type v}
variable {I : Interpreter Q σ Cost} [AddMonoid Cost]

/-- A property of state changes and costs holds for a completed run if it holds for each step
and is preserved by sequencing. This lets different machine models share resource proofs. -/
theorem execute_invariant (Inv : σ → Cost → σ → Prop)
    (hpure : ∀ s, Inv s 0 s)
    (hseq : ∀ s t u a b, Inv s a t → Inv t b u → Inv s (a + b) u)
    (hstep : ∀ {α β} (q : Q α) (next : α → Prog Q β) s,
      Inv s (I.step q next s).cost (I.step q next s).machine)
    {fuel : ℕ} {program : Prog Q α} {s : σ}
    {result : AddWriter Cost α} {final : FuelExecState σ}
    (h : execute I.toModel fuel program s = some (result, final)) :
    Inv s result.tell final.machine := by
  induction fuel generalizing program s result final with
  | zero =>
    cases program with
    | pure a =>
      simp only [Cslib.FreeM.pure_eq_pure, execute_pure,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hpure s
    | liftBind q next => simp only [execute_zero_liftBind] at h; cases h
  | succ fuel ih =>
    cases program with
    | pure a =>
      simp only [Cslib.FreeM.pure_eq_pure, execute_pure,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact hpure s
    | liftBind q next =>
      simp only [execute_liftBind_succ] at h
      cases hr : execute I.toModel fuel (I.step q next s).program (I.step q next s).machine with
      | none => simp [hr] at h
      | some pair =>
        obtain ⟨r, u⟩ := pair
        simp only [hr, Option.pure_def] at h
        obtain ⟨rfl, rfl⟩ := h
        exact hseq _ _ _ _ _ (hstep q next s) (ih hr)

end Algolean.Algorithms.FuelExecMonad

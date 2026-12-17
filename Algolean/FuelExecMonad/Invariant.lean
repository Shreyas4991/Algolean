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

/-- If a query translation preserves each step's cost and carries its state and pending code
to the corresponding target step, then it preserves execution at every fuel budget.
This includes fuel exhaustion and the unused fuel of a successful run. -/
theorem execute_mapQueries {Q₁ Q₂ : Type u → Type u} {τ : Type u}
    {I₁ : Interpreter Q₁ σ Cost} {I₂ : Interpreter Q₂ τ Cost}
    (f : ∀ {ι}, Q₁ ι → Q₂ ι) (g : σ → τ)
    (hstep : ∀ {ι β} (q : Q₁ ι) (next : ι → Prog Q₁ β) (s : σ),
      I₂.step (f q) (fun a => Prog.mapQueries (next a) f) (g s) =
        let pending := I₁.step q next s
        ⟨pending.cost, g pending.machine, pending.program.mapQueries f⟩)
    (fuel : Nat) (program : Prog Q₁ α) (s : σ) :
    execute I₂.toModel fuel (program.mapQueries f) (g s) =
      (execute I₁.toModel fuel program s).map fun (result, final) =>
        (result, ⟨g final.machine, final.fuel⟩) := by
  simp only [execute_eq_run]
  induction fuel generalizing program s with
  | zero => cases program <;> rfl
  | succ fuel ih =>
    cases program with
    | pure _ => rfl
    | liftBind q next =>
      change I₂.run (fuel + 1) (.liftBind (f q) (fun a => Prog.mapQueries (next a) f)) (g s) = _
      simp only [Interpreter.run, hstep, ih, Option.bind_eq_bind, Option.bind_map, Option.map_bind]
      rfl

end Algolean.Algorithms.FuelExecMonad

/-
Copyright (c) 2025 Tanner Duve. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tanner Duve, Shreyas Srinivas, Eric Wieser
-/

module

public import Cslib
public import Cslib.Foundations.Control.Monad.Free
public import Algolean.AddWriter.Basic
public import Algolean.FreeWP.WP

/-!
# Query model

This file defines a simple query language modeled as a free monad over a
parametric type of query operations.

## Main definitions

- `Model Q c`: A model type for a query type `Q : Type u → Type u` and cost type `c`
- `Prog Q α`: The type of programs of query type `Q` and return type `α`.
  This is a free monad under the hood
- `Prog.eval`, `Prog.time`: concrete execution semantics of a `Prog Q α` for a given model of `Q`

## How to set up an algorithm

This model is a lightweight framework for specifying and verifying both the correctness
and complexity of algorithms in lean. To specify an algorithm, one must:
1. Define an inductive type of queries. This type must have at least one index parameter
   which determines the output type of the query. Additionally, it helps to have a parameter `α`
   on which the index type depends. This way, any instance parameters of `α` can be used easily
   for the output types. The signatures of `Model.evalQuery` and `Model.cost` are fixed.
   So you can't supply instances for the index type there.
2. Define a record of the `Model Q C` structure that specifies the evaluation and time (cost) of
   each query.
3. Write your algorithm as a monadic program in `Prog Q α`. With sufficient type annotations
   each query `q : Q` is automatically lifted into `Prog Q α`.

## Tags
query model, free monad, time complexity, Prog
-/

@[expose] public section

namespace Algolean.Algorithms

open Cslib
/--
A model type for a query type `QType` and cost type `Cost`. It consists of
two fields, which respectively define the evaluation and cost of a query.
-/
structure Model (QType : Type u → Type v) (Cost : Type w) where
  /-- Evaluates a query `q : Q ι` to return a result of type `ι`. -/
  evalQuery : QType ι → ι
  /-- Counts the operational cost of a query `q : Q ι` to return a result of type `Cost`.
  The cost could represent any desired complexity measure,
  including but not limited to time complexity. -/
  cost : QType ι → Cost


/-- lift `Model.cost` to `AddWriter Cost ι` -/
abbrev Model.timeQuery
    (M : Model Q Cost) (x : Q ι) : AddWriter Cost ι :=
  AddWriter.mk (M.evalQuery x) (M.cost x)

/--
A program is defined as a Free Monad over a Query type `Q` which operates on a base type `α`
which can determine the input and output types of a query.
-/
abbrev Prog Q α := Cslib.FreeM Q α


/--
The evaluation function of a program `P : Prog Q α` given a model `M : Model Q α` of `Q`
-/
def Prog.eval
    (P : Prog Q α) (M : Model Q Cost) : α :=
  Id.run <| P.liftM fun x => pure (M.evalQuery x)

@[simp, grind =]
theorem Prog.eval_pure (a : α) (M : Model Q Cost) :
    Prog.eval (pure a : Prog Q α) M = a :=
  rfl

@[simp, grind =]
theorem Prog.eval_bind
    (x : Prog Q α) (f : α → Prog Q β) (M : Model Q Cost) :
    Prog.eval (x >>= f) M = Prog.eval (f (x.eval M)) M := by
  simp [Prog.eval]

@[grind =]
theorem Prog.eval_liftBind
    (x : Q α) (f : α → Prog Q β) (M : Model Q Cost) :
    Prog.eval (FreeM.liftBind x f) M = Prog.eval (f <| M.evalQuery x) M := by
  simp [Prog.eval]

@[simp, grind =]
theorem Prog.eval_lift
    (x : Q α) (M : Model Q Cost) :
    Prog.eval (FreeM.lift x) M = M.evalQuery x := by
  rfl

@[simp, grind =]
theorem Prog.eval_map
    (f : α → β) (P : Prog Q α) (M : Model Q Cost) :
    Prog.eval (f <$> P) M = f (P.eval M) := by
  simp [Prog.eval]

/--
The cost function of a program `P : Prog Q α` given a model `M : Model Q α` of `Q`.
The most common use case of this function is to compute time-complexity, hence the name.

In practice this is only well-behaved in the presence of `AddCommMonoid Cost`.
-/
def Prog.time [AddZero Cost]
    (P : Prog Q α) (M : Model Q Cost) : Cost :=
  (P.liftM M.timeQuery).tell

@[simp, grind =]
lemma Prog.time_pure [AddZero Cost] (a : α) (M : Model Q Cost) :
    Prog.time (pure a : Prog Q α) M = 0 := by
  simp [time]

@[grind =]
theorem Prog.time_liftBind [AddZero Cost]
    (x : Q α) (f : α → Prog Q β) (M : Model Q Cost) :
    Prog.time (FreeM.liftBind x f) M = M.cost x + Prog.time (f <| M.evalQuery x) M := by
  simp [Prog.time]

@[simp, grind =]
theorem Prog.time_lift [AddZeroClass Cost]
    (x : Q α) (M : Model Q Cost) :
    Prog.time (FreeM.lift x) M = M.cost x := by
  change Prog.time (FreeM.liftBind x (fun a => pure a)) M = M.cost x
  rw [Prog.time_liftBind]
  change M.cost x + Prog.time (pure (M.evalQuery x) : Prog Q α) M = M.cost x
  rw [Prog.time_pure, add_zero]

@[simp, grind =]
theorem Prog.time_map [AddZero Cost]
    (f : α → β) (P : Prog Q α) (M : Model Q Cost) :
    Prog.time (f <$> P) M = P.time M := by
  induction P with
  | pure a =>
    simp
  | liftBind op cont ih =>
    change Prog.time (FreeM.liftBind op (fun a => f <$> cont a)) M =
      Prog.time (FreeM.liftBind op cont) M
    rw [Prog.time_liftBind, Prog.time_liftBind, ih]

@[simp, grind =]
lemma Prog.time_bind [AddCommMonoid Cost] (M : Model Q Cost)
    (op : Prog Q ι) (cont : ι → Prog Q α) :
    Prog.time (op >>= cont) M =
      Prog.time op M + Prog.time (cont (Prog.eval op M)) M := by
  simp only [eval, time]
  induction op with
  | pure a =>
    simp
  | liftBind op cont' ih =>
    specialize ih (M.evalQuery op)
    simp_all [add_assoc]

/-- The `.ret` of the `AddWriter` interpretation agrees with `eval`.
Private helper for `reduceProg_time`. -/
private lemma Prog.eval_eq_liftM_timeQuery_ret [AddZero Cost]
    (P : Prog Q α) (M : Model Q Cost) :
    P.eval M = (P.liftM M.timeQuery).ret := by
  induction P with
  | pure a => rfl
  | liftBind op cont ih =>
    simp only [eval]
    exact ih (M.evalQuery op)

section Reduction

/-- A reduction structure from query type `Q₁` to query type `Q₂`. -/
structure Reduction (Q₁ Q₂ : Type u → Type u) where
  /-- `reduce (q : Q₁ α)` is a program `P : Prog Q₂ α` that is intended to
  implement `q` in the query type `Q₂` -/
  reduce : Q₁ α → Prog Q₂ α

/--
`Prog.reduceProg` takes a reduction structure from a query `Q₁` to `Q₂` and extends its
`reduce` function to programs on the query type `Q₁`.
-/
abbrev Prog.reduceProg (P : Prog Q₁ α) (red : Reduction Q₁ Q₂) : Prog Q₂ α :=
  P.liftM red.reduce

/-- `mapQueries` replaces each query by one query of the same result type. It specializes
`reduceProg` to translations that preserve the structure of the program. -/
abbrev Prog.mapQueries (p : Prog Q₁ α) (f : ∀ {ι}, Q₁ ι → Q₂ ι) : Prog Q₂ α :=
  p.reduceProg ⟨fun q => FreeM.lift (f q)⟩

/-- Interpreting a reduced program is the same as interpreting each source query through its
reduction. -/
theorem Prog.reduceProg_liftM {m : Type u → Type w} [Monad m] [LawfulMonad m]
    (P : Prog Q₁ α) (red : Reduction Q₁ Q₂)
    (interp₁ : {ι : Type u} → Q₁ ι → m ι)
    (interp₂ : {ι : Type u} → Q₂ ι → m ι)
    (hCorrect : ∀ {ι} (q : Q₁ ι), (red.reduce q).liftM interp₂ = interp₁ q) :
    (P.reduceProg red).liftM interp₂ = P.liftM interp₁ := by
  induction P with
  | pure a => rfl
  | liftBind q f ih =>
      simp only [reduceProg, FreeM.liftBind_eq, FreeM.bind_eq_bind,
        FreeM.liftM_bind, FreeM.liftM_lift]
      rw [hCorrect q]
      apply congrArg (fun k => interp₁ q >>= k)
      funext a
      apply ih

/-- A reduction preserves evaluation when it correctly implements each query. -/
theorem Prog.reduceProg_eval
    (P : Prog Q₁ α) (red : Reduction Q₁ Q₂)
    (M₁ : Model Q₁ Cost₁) (M₂ : Model Q₂ Cost₂)
    (hCorrect : ∀ {ι} (q : Q₁ ι), (red.reduce q).eval M₂ = M₁.evalQuery q) :
    (P.reduceProg red).eval M₂ = P.eval M₁ := by
  simp only [reduceProg, Prog.eval]
  induction P with
  | pure a => rfl
  | liftBind op cont ih =>
    simp_all only [eval, FreeM.liftBind_eq, FreeM.bind_eq_bind, FreeM.liftM_bind, FreeM.liftM_lift,
      Id.run_bind, pure_bind]

/-- The cost of a reduced program decomposes as the sum of per-query reduction costs. -/
theorem Prog.reduceProg_time [AddCommMonoid Cost]
    (P : Prog Q₁ α) (red : Reduction Q₁ Q₂)
    (M₁ : Model Q₁ Cost₁) (M₂ : Model Q₂ Cost)
    (hCorrect : ∀ {ι} (q : Q₁ ι), (red.reduce q).eval M₂ = M₁.evalQuery q) :
    (P.reduceProg red).time M₂ =
      (P.liftM (fun q => AddWriter.mk (M₁.evalQuery q)
        ((red.reduce q).time M₂))).tell := by
  simp only [reduceProg, Prog.time]
  induction P with
  | pure a => rfl
  | liftBind op cont ih =>
    simp only [FreeM.liftBind_eq, FreeM.bind_eq_bind,
      FreeM.liftM_bind, FreeM.liftM_lift]
    change (FreeM.liftM M₂.timeQuery (red.reduce op)).tell +
      (FreeM.liftM M₂.timeQuery (FreeM.liftM red.reduce
        (cont (FreeM.liftM M₂.timeQuery (red.reduce op)).ret))).tell = _
    rw [← Prog.eval_eq_liftM_timeQuery_ret (red.reduce op) M₂, hCorrect op]
    simp_all only [eval_eq_liftM_timeQuery_ret, AddWriter.tell_bind]

end Reduction

section FreeMExtras
/-!
## Extras

This section contain extras needed for this repo to work until FreeM is fixed upstream
-/
instance instCoeOutFreeM {Q α} : CoeOut (Q α) (FreeM Q α) where
  coe := FreeM.lift

end FreeMExtras

section WeakestPrecondition
/-!
## Weakest preconditions for query programs

A `Prog Q α` is by definition a `FreeM Q α`, so the weakest-precondition framework of
`Algolean.FreeWP.WP` applies to query-model algorithms verbatim. The bridge is a *logical handler*
read off a model: a `Model Q Cost` already carries an interpreter `evalQuery : Q ι → ι`, and viewing
that as an interpreter into `Id` produces a handler over `Prop` assertions, against which
we can state Hoare triples about the *result value* a program computes under the model.

The assertions track only the returned value, so the cost field plays no role here. This works
for a model over *any* cost type, with no algebraic structure required. To register a query
type's canonical model as the default for `vcgen`/`Triple` reasoning, provide a `HasModel`
instance; the global `WP (Prog Q α) α Prop EStack⟨⟩` instance then fires automatically.
-/

open Cslib Cslib.FreeM Lean.Order Std.WP

variable {Q : Type u → Type v} {Cost : Type w} {ι α : Type u}

/-- The logical handler induced by a model `M : Model Q Cost`: interpret each query through
`M.evalQuery` into `Id` (where `pure` is the identity), then take its weakest precondition over
`Prop` assertions. This is the bridge that turns a query model into a `Std.WP` effect, so
`vcgen`/`Triple` reasoning works on any `Prog Q α`. -/
def Model.handler (M : Model Q Cost) : LHandler Q Prop EStack⟨⟩ :=
  LHandler.ofInterp (m := Id) (fun _ q => M.evalQuery q)

/-- A query type equipped with a designated default cost model. Registering an instance lets the
generic `HasHandler`/`WP (Prog Q α) α Prop EStack⟨⟩` instances fire, so query programs plug into
`Std.WP`'s `Triple`/`vcgen` infrastructure with no per-type boilerplate. -/
class HasModel (Q : Type u → Type v) (Cost : outParam (Type w)) where
  /-- The designated default model for `Q`. -/
  model : Model Q Cost

/-- Generic handler instance: every query type with a default `HasModel` gets the WP framework over
`Prop` assertions, induced by that model. This is the single instance that "generates" a handler
for an arbitrary model. -/
instance instHasHandlerOfModel [HasModel Q Cost] : HasHandler Q Prop EStack⟨⟩ where
  handler := (HasModel.model (Cost := Cost)).handler

/-- Adequacy for the query model: the WP of a query program against a model's handler agrees with
`Std.WP`'s WP of its `Id`-interpretation under that model — i.e. with what the program
`eval`uates to. -/
theorem Model.wp_eq_wp_interp (M : Model Q Cost) (P : Prog Q α) :
    wpH M.handler P = WP.trans (P.liftM (fun {_} q => (M.evalQuery q : Id _))) := by
  induction P using FreeM.induction with
  | pure a => rfl
  | lift_bind op k ih =>
    rw [bind_eq_bind, wpH_liftBind]
    apply PredTrans.ext
    intro post E
    rw [PredTrans.apply_Bind_bind, handler, LHandler.ofInterp_apply, WP.trans_apply_eq,
      Id.wp_apply_eq]
    exact congrArg (fun t => PredTrans.apply t post E) (ih (M.evalQuery op))


theorem FreeM.liftM_bind_id {F : Type u → Type v} {α β : Type u}
    (interp : {ι : Type u} → F ι → ι) (x : FreeM F α)
    (f : α → FreeM F β) :
    (x >>= f).liftM (fun {_} q => (interp q : Id _)) =
      (f (x.liftM (fun {_} q => (interp q : Id _)))).liftM
        (fun {_} q => (interp q : Id _)) := by
  induction x with
  | pure a => rfl
  | lift_bind op cont ih => exact ih (interp op)

/-- The single-query Hoare spec, generic over any registered model: to establish postcondition `Q'`
after running a query `q`, it suffices that `Q'` holds of the value `HasModel.model.evalQuery q`
that the model returns. Tagged `@[spec]` so `vcgen` discharges every lifted query automatically. -/
@[spec]
theorem Spec.query [HasModel Q Cost] (q : Q ι) {Q' : ι → Prop} :
    Triple (FreeM.lift q : Prog Q ι)
      (Q' ((HasModel.model : Model Q Cost).evalQuery q)) Q' () :=
  ⟨by
    rw [wp_lift]
    change _ ⊑ wp ((HasModel.model : Model Q Cost).evalQuery q : Id ι) Q' ()
    rw [Id.wp_apply_eq]
    exact id⟩

theorem Spec.pure_FreeM {F : Type u → Type v} {α : Type u} [HasHandler F Prop EStack⟨⟩]
    (a : α) {Q' : α → Prop} :
    Triple (FreeM.pure a : FreeM F α) (Q' a) Q' () :=
  ⟨by rw [FreeM.pure_eq_pure, wp_pure]; exact id⟩

/-- Adequacy bridge: a Hoare triple over `Prop` with trivial precondition yields a fact about the
value the program `eval`uates to under the registered model. This turns a `vcgen` proof about a
`Prog Q` program directly into a statement about `Prog.eval`. -/
theorem eval_of_triple [HasModel Q Cost] {prog : Prog Q α} {φ : α → Prop}
    (h : ⦃ True ⦄ prog ⦃ fun r => φ r ⦄) :
    φ (prog.eval (HasModel.model : Model Q Cost)) := by
  have hwp := h.le_wp trivial
  change (wpH (HasModel.model (Cost := Cost)).handler prog).apply φ () at hwp
  rw [(HasModel.model (Cost := Cost)).wp_eq_wp_interp prog,
    WP.trans_apply_eq, Id.wp_apply_eq] at hwp
  exact hwp

end WeakestPrecondition

end Algorithms

end Algolean

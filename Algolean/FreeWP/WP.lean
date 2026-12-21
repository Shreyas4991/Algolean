/-
Copyright (c) 2025 Tanner Duve (Logical Intelligence). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tanner Duve
-/

module

public import Cslib.Foundations.Control.Monad.Free
public import Std.WP

/-!
# Weakest preconditions for `FreeM` programs

This file assigns logical conditions to the primitive operations of a `FreeM` program.
The resulting `Lean.Order.PredTrans` interpretation provides the `Std.WP.WPMonad` instances
used by `vcgen`. An operation can be specified by when it is allowed to run and which results
it may return, without an executable interpreter.
-/

@[expose] public section

namespace Cslib.FreeM

open Lean.Order Std.WP

universe u v w z r

variable {F G : Type u → Type v} {Pred : Type w} {EPred : Type z}
variable [Assertion Pred] [Assertion EPred] {α β : Type u}

/-- A monotone predicate transformer for every primitive operation. -/
structure LHandler (F : Type u → Type v) (Pred : Type w) (EPred : Type z)
    [Assertion Pred] [Assertion EPred] where
  /-- Interpret a primitive operation. -/
  trans {ι : Type u} : F ι → PredTrans Pred EPred ι

/-- Weaker postconditions yield weaker preconditions. -/
theorem LHandler.monotone (H : LHandler F Pred EPred) {ι : Type u} (op : F ι)
    (Q Q' : ι → Pred) (E E' : EPred) (hE : E ⊑ E') (hQ : Q ⊑ Q') :
    (H.trans op).apply Q E ⊑ (H.trans op).apply Q' E' :=
  (H.trans op).apply_mono hQ hE

instance : CoeFun (LHandler F Pred EPred) (fun _ => {ι : Type u} → F ι → PredTrans Pred EPred ι) :=
  ⟨LHandler.trans⟩

/-- Independent preconditions and relational postconditions for primitive operations. -/
structure OperationSpec (F : Type u → Type v) : Type (max (u + 1) v) where
  /-- The operation is enabled. -/
  pre {ι : Type u} (op : F ι) : Prop
  /-- The operation permits this result. -/
  post {ι : Type u} (op : F ι) (out : ι) : Prop

namespace OperationSpec

/-- Require the operation to be enabled and every permitted result to satisfy the continuation. -/
def toHandler (S : OperationSpec F) : LHandler F Prop EStack⟨⟩ where
  trans op := PredTrans.mk (fun Q _ => S.pre op ∧ ∀ out, S.post op out → Q out)
    (fun hQ _ ⟨hp, h⟩ => ⟨hp, fun a ha => hQ a (h a ha)⟩)

@[simp] theorem apply_toHandler (S : OperationSpec F) {ι : Type u} (op : F ι)
    (Q : ι → Prop) (E : EStack⟨⟩) :
    (S.toHandler op).apply Q E = (S.pre op ∧ ∀ out, S.post op out → Q out) := by
  simp only [toHandler, PredTrans.apply_mk]

end OperationSpec

namespace LHandler

/-- Combine handlers for disjoint effect signatures. -/
def sum (H₁ : LHandler F Pred EPred) (H₂ : LHandler G Pred EPred) :
    LHandler (fun α => F α ⊕ G α) Pred EPred where
  trans op := Sum.elim H₁.trans H₂.trans op

@[simp] theorem sum_inl (H₁ : LHandler F Pred EPred) (H₂ : LHandler G Pred EPred)
    {ι : Type u} (x : F ι) :
    LHandler.sum H₁ H₂ (Sum.inl x : F ι ⊕ G ι) = H₁ x := rfl

@[simp] theorem sum_inr (H₁ : LHandler F Pred EPred) (H₂ : LHandler G Pred EPred)
    {ι : Type u} (y : G ι) :
    LHandler.sum H₁ H₂ (Sum.inr y : F ι ⊕ G ι) = H₂ y := rfl

/-- Derive a logical handler from an interpreter into a monad with weakest preconditions. -/
def ofInterp {m : Type u → Type r} [∀ ι, WP (m ι) ι Pred EPred]
    (interp : ∀ ι : Type u, F ι → m ι) : LHandler F Pred EPred where
  trans op := WP.trans (interp _ op)

@[simp] theorem ofInterp_apply {m : Type u → Type r} [∀ ι, WP (m ι) ι Pred EPred]
    (interp : ∀ ι : Type u, F ι → m ι) {ι : Type u} (op : F ι) :
    LHandler.ofInterp interp op = WP.trans (interp ι op) := rfl

end LHandler

/-- Extend a logical handler to a free program using the universal property of `FreeM`. -/
def wpH (H : LHandler F Pred EPred) (x : FreeM F α) : PredTrans Pred EPred α :=
  x.liftM H.trans

@[simp] theorem wpH_pure (H : LHandler F Pred EPred) (a : α) :
    wpH H (pure a : FreeM F α) = Pure.pure a := rfl

theorem wpH_liftBind (H : LHandler F Pred EPred) {ι : Type u}
    (op : F ι) (k : ι → FreeM F α) :
    wpH H ((lift op : FreeM F ι) >>= k) = H op >>= fun x => wpH H (k x) := rfl

@[simp] theorem wpH_lift (H : LHandler F Pred EPred) {ι : Type u} (op : F ι) :
    wpH H (lift op : FreeM F ι) = H op := liftM_lift _ op

@[simp] theorem wpH_bind (H : LHandler F Pred EPred) (x : FreeM F α) (f : α → FreeM F β) :
    wpH H (x >>= f) = wpH H x >>= fun a => wpH H (f a) := liftM_bind H.trans x f

/-- The free extension of monotone primitive transformers is monotone. -/
theorem wpH_monotone (H : LHandler F Pred EPred) (x : FreeM F α)
    (Q Q' : α → Pred) (E E' : EPred) (hE : E ⊑ E') (hQ : Q ⊑ Q') :
    (wpH H x).apply Q E ⊑ (wpH H x).apply Q' E' :=
  (wpH H x).apply_mono hQ hE

/-- Interpreting the syntax through logical handlers is sound for any `Std.WP.WPMonad`.
The new API assumes only refinement for pure and bind, so generic adequacy is an entailment. -/
theorem wpH_ofInterp_le_wp_liftM
    {m : Type u → Type r} [Monad m] [WPMonad m Pred EPred]
    (interp : ∀ ι : Type u, F ι → m ι) (x : FreeM F α) (Q : α → Pred) (E : EPred) :
    (wpH (LHandler.ofInterp interp) x).apply Q E ⊑
      wp (x.liftM (fun {_} => interp _)) Q E := by
  induction x with
  | pure a =>
    rw [wpH_pure, PredTrans.apply_Pure_pure]
    exact WPMonad.pure_le_wp_pure (m := m) a Q E
  | lift_bind op k ih =>
    change (wpH (LHandler.ofInterp interp) (lift op >>= k)).apply Q E ⊑ _
    rw [wpH_liftBind, PredTrans.apply_Bind_bind]
    exact PartialOrder.rel_trans
      (WP.wp_monotone_post (x := interp _ op) (fun a => ih a))
      (WPMonad.bind_le_wp_bind (interp _ op) _ Q E)

/-- Select the default logical handler for a free effect signature. -/
class HasHandler (F : Type u → Type v) (Pred : outParam (Type w)) (EPred : outParam (Type z))
    [Assertion Pred] [Assertion EPred] where
  /-- The selected logical handler. -/
  handler : LHandler F Pred EPred

instance instWPFreeM [HasHandler F Pred EPred] : WP (FreeM F α) α Pred EPred where
  trans := wpH HasHandler.handler

instance instWPMonadFreeM [HasHandler F Pred EPred] : WPMonad (FreeM F) Pred EPred where
  toWP _ := inferInstance
  pure_le_wp_pure a Q E := by
    change Q a ⊑ (wpH HasHandler.handler (pure a : FreeM F _)).apply Q E
    rw [wpH_pure, PredTrans.apply_Pure_pure]
  bind_le_wp_bind x f Q E := by
    change (wpH _ x).apply _ E ⊑ (wpH _ (x >>= f)).apply Q E
    rw [wpH_bind, PredTrans.apply_Bind_bind]
    exact PartialOrder.rel_refl

/-- A program that immediately returns a value requires exactly its postcondition at that value. -/
@[simp] theorem wp_pure [HasHandler F Pred EPred] (a : α) (Q : α → Pred) (E : EPred) :
    wp (pure a : FreeM F α) Q E = Q a :=
  PredTrans.apply_Pure_pure a Q E

/-- Sequencing composes the weakest preconditions selected by the logical handler. -/
@[simp] theorem wp_bind [HasHandler F Pred EPred]
    (x : FreeM F α) (f : α → FreeM F β) (Q : β → Pred) (E : EPred) :
    wp (x >>= f) Q E = wp x (fun a => wp (f a) Q E) E := by
  change (wpH HasHandler.handler (x >>= f)).apply Q E = _
  rw [wpH_bind, PredTrans.apply_Bind_bind]
  rfl

/-- The WP of a primitive query is the transformer selected by its logical handler. -/
@[simp] theorem wp_lift [HasHandler F Pred EPred] (op : F α) (Q : α → Pred) (E : EPred) :
    wp (lift op : FreeM F α) Q E = (HasHandler.handler op).apply Q E := by
  change (wpH _ (lift op)).apply Q E = _
  rw [wpH_lift]

/-- The generic primitive-operation rule, with lower priority than effect-specific rules. -/
@[spec low]
theorem Spec.lift_FreeM [HasHandler F Pred EPred] (op : F α) {Q : α → Pred} {E : EPred} :
    Triple (lift op : FreeM F α) ((HasHandler.handler op).apply Q E) Q E :=
  ⟨by rw [wp_lift]⟩

end Cslib.FreeM

import Mathlib.Data.Set.Finite.Lattice
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.TermEvaluation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.TermSyntax

universe s x u

namespace UniversalAlgebra.Term

variable {S : Signature.{s}} {X : Type x} {A : Type u}

/-- The recursive equations characterize evaluation as a function on terms. -/
theorem eval_eq_iff (M : Algebra S A) (v : X → A) (f : Term S X → A) :
    ((∀ a, f (.var a) = v a) ∧
      (∀ σ (children : Fin (S.arity σ) → Term S X),
        f (.app σ children) = M.op σ (fun i => f (children i)))) ↔
      f = eval M v := by
  constructor
  · rintro ⟨hvar, happ⟩
    funext t
    induction t with
    | var a => simpa only [eval_var] using hvar a
    | app σ children ih =>
        rw [happ, eval_app]
        exact congrArg (M.op σ) (funext ih)
  · rintro rfl
    exact ⟨eval_var M v, eval_app M v⟩

/-- Every term involves finitely many variables. -/
theorem support_finite (t : Term S X) : t.support.Finite := by
  induction t with
  | var a =>
      rw [support_var]
      exact Set.finite_singleton a
  | app σ children ih =>
      rw [support_app]
      exact Set.finite_iUnion ih

/-- Agreement on the occurring variables suffices for equal term values. -/
theorem eval_eq_of_eqOn_support (M : Algebra S A) (t : Term S X) {v w : X → A}
    (h : Set.EqOn v w t.support) : eval M v t = eval M w t := by
  induction t with
  | var a =>
      simpa only [eval_var] using h (Set.mem_singleton a)
  | app σ children ih =>
      rw [eval_app, eval_app]
      apply congrArg (M.op σ)
      funext i
      exact ih i (fun _ ha => h (Set.mem_iUnion_of_mem i ha))

/-- Regard each variable of a term as an element of a context containing its support. -/
def restrictVariables (t : Term S X) (context : Set X) (h : t.support ⊆ context) :
    Term S context :=
  TermEvaluationSpec.restrictVariablesValue t context h

/-- The restricted term can be evaluated using any assignment that agrees on its occurring variables. -/
theorem eval_restrictVariables_of_agree (M : Algebra S A) (t : Term S X) (context : Set X)
    (h : t.support ⊆ context) (v : X → A) (w : context → A)
    (hagree : ∀ a (ha : a ∈ t.support), w ⟨a, h ha⟩ = v a) :
    eval M w (t.restrictVariables context h) = eval M v t := by
  induction t with
  | var a =>
      simpa only [restrictVariables, TermEvaluationSpec.restrictVariablesValue, eval_var]
        using hagree a (Set.mem_singleton a)
  | app σ children ih =>
      simp only [restrictVariables, TermEvaluationSpec.restrictVariablesValue, eval_app]
      apply congrArg (M.op σ)
      funext i
      exact ih i (fun _ ha => h (Set.mem_iUnion_of_mem i ha))
        (fun a ha => hagree a (Set.mem_iUnion_of_mem i ha))

/-- Evaluating after restricting the term and its assignment recovers the original value. -/
theorem eval_restrictVariables (M : Algebra S A) (t : Term S X) (context : Set X)
    (h : t.support ⊆ context) (v : X → A) :
    eval M (fun a : context => v a) (t.restrictVariables context h) = eval M v t :=
  eval_restrictVariables_of_agree M t context h v (fun a : context => v a) (fun _ _ => rfl)

end UniversalAlgebra.Term

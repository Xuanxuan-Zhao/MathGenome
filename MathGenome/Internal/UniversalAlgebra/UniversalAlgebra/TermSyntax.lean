import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.TermSyntax

universe s x u

namespace UniversalAlgebra.Term

variable {S : Signature.{s}} {X : Type x} {A : Type u}

/-- Evaluate a term in the algebra `M` under the assignment `v`. -/
def eval (M : Algebra S A) (v : X → A) (t : Term S X) : A :=
  TermSyntaxSpec.evalValue M v t

@[simp]
theorem eval_var (M : Algebra S A) (v : X → A) (a : X) :
    eval M v (.var a) = v a := rfl

@[simp]
theorem eval_app (M : Algebra S A) (v : X → A) (σ : S.Symbol)
    (children : Fin (S.arity σ) → Term S X) :
    eval M v (.app σ children) = M.op σ (fun i => eval M v (children i)) := rfl

/-- The variables occurring in a term. -/
def support (t : Term S X) : Set X :=
  TermSyntaxSpec.supportValue t

@[simp]
theorem support_var (v : X) : support (Term.var (S := S) v) = {v} := rfl

@[simp]
theorem support_app (σ : S.Symbol) (children : Fin (S.arity σ) → Term S X) :
    support (.app σ children) = ⋃ i, support (children i) := rfl

theorem support_app_of_arity_zero (σ : S.Symbol) (children : Fin (S.arity σ) → Term S X)
    (h : S.arity σ = 0) : support (.app σ children) = ∅ := by
  ext v
  rw [support_app, Set.mem_iUnion]
  exact iff_false_intro (fun ⟨i, _⟩ => Fin.elim0 (Fin.cast h i))

/-- A term is closed when it contains no variables. -/
def IsClosed (t : Term S X) : Prop := t.support = ∅

theorem var_ne_app (v : X) (σ : S.Symbol) (children : Fin (S.arity σ) → Term S X) :
    Term.var v ≠ Term.app σ children := by
  intro h
  cases h

end UniversalAlgebra.Term

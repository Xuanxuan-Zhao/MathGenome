import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.AbsoluteTermAlgebra
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Homomorphisms

universe s x y z u

namespace UniversalAlgebra.Term

variable {S : Signature.{s}} {X : Type x} {Y : Type y} {Z : Type z} {A : Type u}

/-- Simultaneously substitute the term `s a` for each variable `a`. -/
def subst (s : X → Term S Y) : Term S X → Term S Y :=
  eval (algebra S Y) s

@[simp]
theorem subst_var (s : X → Term S Y) (a : X) : subst s (.var a) = s a := rfl

@[simp]
theorem subst_app (s : X → Term S Y) (σ : S.Symbol)
    (children : Fin (S.arity σ) → Term S X) :
    subst s (.app σ children) = .app σ (fun i => subst s (children i)) := rfl

/-- Simultaneous substitution as a homomorphism of absolute term algebras. -/
def substHom (s : X → Term S Y) : Hom (algebra S X) (algebra S Y) where
  toFun := subst s
  map_op' := subst_app s

@[simp]
theorem substHom_apply (s : X → Term S Y) (p : Term S X) :
    substHom s p = subst s p := rfl

/-- The variable images determine a homomorphism between absolute term algebras. -/
theorem substHom_unique (s : X → Term S Y) (f : Hom (algebra S X) (algebra S Y))
    (h : ∀ a, f (.var a) = s a) : f = substHom s := by
  apply Hom.ext
  intro p
  rw [substHom_apply]
  induction p with
  | var a => exact h a
  | app σ children ih =>
    change f ((algebra S X).op σ children) = subst s (.app σ children)
    rw [f.map_op, subst_app]
    exact congrArg (Term.app σ) (funext ih)

/-- A nullary node keeps its symbol under substitution, with the unique empty tuple. -/
theorem subst_nullary (s : X → Term S Y) (σ : S.Symbol)
    (children : Fin (S.arity σ) → Term S X) (targetChildren : Fin (S.arity σ) → Term S Y)
    (h : S.arity σ = 0) : subst s (.app σ children) = .app σ targetChildren := by
  rw [subst_app]
  apply congrArg (Term.app σ)
  funext i
  exact Fin.elim0 (Fin.cast h i)

@[simp]
theorem subst_variable (p : Term S X) : subst Term.variable p = p := by
  induction p with
  | var a => rfl
  | app σ children ih => simp only [subst_app, ih]

theorem subst_id : subst (Term.variable (S := S) (X := X)) = id :=
  funext subst_variable

@[simp]
theorem subst_subst (s : X → Term S Y) (t : Y → Term S Z) (p : Term S X) :
    subst t (subst s p) = subst (subst t ∘ s) p := by
  induction p with
  | var a => rfl
  | app σ children ih => simp only [subst_app, ih]

theorem subst_comp (s : X → Term S Y) (t : Y → Term S Z) :
    subst t ∘ subst s = subst (subst t ∘ s) :=
  funext (subst_subst s t)

@[simp]
theorem eval_subst (M : Algebra S A) (v : Y → A) (s : X → Term S Y) (p : Term S X) :
    eval M v (subst s p) = eval M (eval M v ∘ s) p := by
  induction p with
  | var a => rfl
  | app σ children ih => simp only [subst_app, eval_app, ih]

theorem eval_comp_subst (M : Algebra S A) (v : Y → A) (s : X → Term S Y) :
    eval M v ∘ subst s = eval M (eval M v ∘ s) :=
  funext (eval_subst M v s)

/-- Rename variables by substituting the corresponding variable leaves. -/
def rename (f : X → Y) : Term S X → Term S Y :=
  subst (Term.variable ∘ f)

end UniversalAlgebra.Term

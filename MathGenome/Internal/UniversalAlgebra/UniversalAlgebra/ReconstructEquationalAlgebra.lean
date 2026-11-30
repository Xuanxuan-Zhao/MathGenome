import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FinitaryTermMonad

universe u v

namespace UniversalAlgebra.EquationalSetAlgebra

open CategoryTheory

variable (S : Signature.{u}) (E : Set (ContextualIdentity S))

/-- The class of a symbol applied to the variables of its arity, lifted into the base universe. -/
def symbolClass (σ : S.Symbol) : (termMonad S E).obj (ULift.{u} (Fin (S.arity σ))) :=
  Quotient.mk (contextualCongruence S E _).toSetoid
    (Term.app σ (fun i => Term.var (ULift.up i)))

/-- Relabelling a symbol's class replaces its own variables by the given tuple. -/
theorem termMonad_map_symbolClass (X : Type u) (σ : S.Symbol) (a : Fin (S.arity σ) → X) :
    ((termMonad S E).map (TypeCat.ofHom (fun i : ULift.{u} (Fin (S.arity σ)) => a i.down))).hom.toFun
        (symbolClass S E σ) =
      Quotient.mk (contextualCongruence S E X).toSetoid (Term.app σ (fun i => Term.var (a i))) :=
  termMonad_map_mk S E _ X _ _

/-- Interpret a basic operation by relabelling its class and applying the monad algebra action. -/
def reconstructedAlgebra (A : (termMonad S E).Algebra) : Algebra S A.A :=
  ⟨fun σ a =>
    A.a.hom.toFun (((termMonad S E).map (TypeCat.ofHom (fun i => a i.down))).hom.toFun
      (symbolClass S E σ))⟩

theorem reconstructedAlgebra_op (A : (termMonad S E).Algebra) (σ : S.Symbol)
    (a : Fin (S.arity σ) → A.A) :
    (reconstructedAlgebra S E A).op σ a =
      A.a.hom.toFun
        (Quotient.mk (contextualCongruence S E A.A).toSetoid (Term.app σ (fun i => Term.var (a i)))) :=
  congrArg A.a.hom.toFun (termMonad_map_symbolClass S E A.A σ a)

private theorem flatten_symbolClass (X : Type u) (σ : S.Symbol)
    (children : Fin (S.arity σ) → Term S X) :
    let b := fun i => Quotient.mk (contextualCongruence S E X).toSetoid (children i)
    ((termMonad S E).μ.app X).hom.toFun
        (((termMonad S E).map
          (TypeCat.ofHom (fun i : ULift.{u} (Fin (S.arity σ)) => b i.down))).hom.toFun
          (symbolClass S E σ)) =
      Quotient.mk (contextualCongruence S E X).toSetoid (Term.app σ children) := by
  intro b
  have relabel := termMonad_map_symbolClass S E (ContextualTerms S E X) σ b
  have flatten := termMonad_mul_mk S E X (Term.app σ (fun i => Term.var (b i)))
  exact (congrArg ((termMonad S E).μ.app X).hom.toFun relabel).trans
    (flatten.trans (freeObject_op_mk S E X σ children))

/-- Evaluating a term at the identity assignment is the action on its class. -/
theorem eval_reconstructed (A : (termMonad S E).Algebra) (t : Term S A.A) :
    t.eval (reconstructedAlgebra S E A) id =
      A.a.hom.toFun (Quotient.mk (contextualCongruence S E A.A).toSetoid t) := by
  induction t with
  | var x =>
    exact (types_congr_hom A.unit x).symm
  | app σ children ih =>
    rw [Term.eval_app]
    simp only [ih]
    let b : Fin (S.arity σ) → (termMonad S E).obj A.A :=
      fun i => Quotient.mk (contextualCongruence S E A.A).toSetoid (children i)
    let f : ULift.{u} (Fin (S.arity σ)) ⟶ (termMonad S E).obj A.A :=
      TypeCat.ofHom (fun i => b i.down)
    change A.a.hom.toFun (((termMonad S E).map (f ≫ A.a)).hom.toFun (symbolClass S E σ)) = _
    rw [(termMonad S E).toFunctor.map_comp f A.a]
    have h := types_congr_hom A.assoc
      (((termMonad S E).map f).hom.toFun (symbolClass S E σ))
    exact h.symm.trans (congrArg A.a.hom.toFun (flatten_symbolClass S E A.A σ children))

/-- Evaluation under an assignment acts on the class obtained by renaming the variables. -/
theorem eval_reconstructed_rename (A : (termMonad S E).Algebra) {X : Type v}
    (a : X → A.A) (t : Term S X) :
    t.eval (reconstructedAlgebra S E A) a =
      A.a.hom.toFun (Quotient.mk (contextualCongruence S E A.A).toSetoid (t.rename a)) := by
  rw [← eval_reconstructed S E A (t.rename a)]
  exact (Term.eval_subst (reconstructedAlgebra S E A) id (Term.variable ∘ a) t).symm

/-- Each declared equation holds because its renamed sides form a generating instance. -/
theorem reconstructedAlgebra_satisfies (A : (termMonad S E).Algebra) :
    (reconstructedAlgebra S E A).SatisfiesIdentities E := by
  intro e he a
  rw [eval_reconstructed_rename, eval_reconstructed_rename]
  exact congrArg A.a.hom.toFun
    (Quotient.sound (contextualCongruence_of_instance S E A.A e he (Term.variable ∘ a)))

/-- The Set-model reconstructed from a term-monad algebra on the same carrier. -/
def reconstruct (A : (termMonad S E).Algebra) : EquationalSetAlgebra.{u, u} S E :=
  ofAlgebra (reconstructedAlgebra S E A) (reconstructedAlgebra_satisfies S E A)

/-- Monad algebra morphisms preserve the reconstructed operations. -/
theorem reconstructedAlgebra_map_op {A B : (termMonad S E).Algebra} (f : A ⟶ B)
    (σ : S.Symbol) (a : Fin (S.arity σ) → A.A) :
    f.f.hom.toFun ((reconstructedAlgebra S E A).op σ a) =
      (reconstructedAlgebra S E B).op σ (f.f.hom.toFun ∘ a) := by
  let g : ULift.{u} (Fin (S.arity σ)) ⟶ A.A := TypeCat.ofHom (fun i => a i.down)
  change f.f.hom.toFun (A.a.hom.toFun (((termMonad S E).map g).hom.toFun (symbolClass S E σ))) =
    B.a.hom.toFun (((termMonad S E).map (g ≫ f.f)).hom.toFun (symbolClass S E σ))
  rw [(termMonad S E).toFunctor.map_comp g f.f]
  exact (types_congr_hom f.h (((termMonad S E).map g).hom.toFun (symbolClass S E σ))).symm

/-- Reconstruct the Set-model homomorphism on the underlying function of an algebra morphism. -/
def reconstructHom {A B : (termMonad S E).Algebra} (f : A ⟶ B) :
    reconstruct S E A ⟶ reconstruct S E B :=
  ⟨f.f.hom.toFun, reconstructedAlgebra_map_op S E f⟩

end UniversalAlgebra.EquationalSetAlgebra

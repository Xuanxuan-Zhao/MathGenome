import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitaryTermMonad

universe u v

namespace UniversalAlgebra.ReconstructEquationalAlgebraSpec

open CategoryTheory
open ContextualTermQuotientSpec (Equation congruenceValue)
open FinitaryTermMonadSpec (monadValue)

variable (S : Signature.{u}) (E : Set (Equation S))

def SymbolClassType :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (σ : S.Symbol),
    (monadValue S E).obj (ULift.{u} (Fin (S.arity σ)))

/-- The class of a basic symbol applied to its distinct variables in the lifted arity. -/
def symbolClassValue : SymbolClassType.{u} := fun S E σ =>
  Quotient.mk (congruenceValue S E (ULift.{u} (Fin (S.arity σ)))).toSetoid
    (Term.app σ (fun i => Term.var (ULift.up i)))

def AlgebraType :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (A : (monadValue S E).Algebra),
    Algebra S A.A

/-- Interpret a symbol by transporting its class along the tuple and applying the action. -/
def algebraValue : AlgebraType.{u} := fun S E A =>
  ⟨fun σ a =>
    A.a.hom.toFun (((monadValue S E).map (TypeCat.ofHom (fun i => a i.down))).hom.toFun
      (symbolClassValue S E σ))⟩

def EvaluationOnClassesType : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (A : (monadValue S E).Algebra)
    (t : Term S A.A),
    TermSyntaxSpec.evalValue (algebraValue S E A) id t =
      A.a.hom.toFun (Quotient.mk (congruenceValue S E A.A).toSetoid t)

def EvaluationUnderAssignmentType : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (A : (monadValue S E).Algebra)
    {X : Type v} (a : X → A.A) (t : Term S X),
    TermSyntaxSpec.evalValue (algebraValue S E A) a t =
      A.a.hom.toFun (Quotient.mk (congruenceValue S E A.A).toSetoid
        (SubstitutionSpec.renameValue a t))

def SatisfiesEquationsType : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (A : (monadValue S E).Algebra),
    IdentitySemanticsSpec.satisfiesIdentitiesValue (algebraValue S E A) E

def MapPreservesOperationsType : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) {A B : (monadValue S E).Algebra}
    (f : A ⟶ B) (σ : S.Symbol) (a : Fin (S.arity σ) → A.A),
    f.f.hom.toFun ((algebraValue S E A).op σ a) =
      (algebraValue S E B).op σ (f.f.hom.toFun ∘ a)

end UniversalAlgebra.ReconstructEquationalAlgebraSpec

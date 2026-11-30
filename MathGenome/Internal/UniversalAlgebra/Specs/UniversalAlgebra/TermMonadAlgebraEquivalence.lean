import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.ReconstructEquationalAlgebra

universe u

namespace UniversalAlgebra.TermMonadAlgebraEquivalenceSpec

open CategoryTheory
open ContextualTermQuotientSpec (Equation congruenceValue)
open EquationalSetAlgebraSpec (objectValue forgetValue)
open FreeEquationalSetAlgebraSpec (adjunctionValue liftValue)
open FinitaryTermMonadSpec (monadValue)
open ReconstructEquationalAlgebraSpec (algebraValue)

local instance (S : Signature.{u}) (E : Set (Equation S)) :
    Category (objectValue.{u, u} S E) :=
  EquationalSetAlgebraSpec.categoryValue S E

def ComparisonType :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)),
    objectValue.{u, u} S E ⥤ (monadValue S E).Algebra

def comparisonValue : ComparisonType.{u} := fun S E =>
  Monad.comparison (adjunctionValue S E)

def ComparisonActionType : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (A : objectValue.{u, u} S E),
    ((comparisonValue S E).obj A).a =
      (forgetValue S E).map (liftValue S E A.val.Carrier A id)

def ComparisonActionOnClassesType : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (A : objectValue.{u, u} S E)
    (t : Term S A.val.Carrier),
    ((comparisonValue S E).obj A).a.hom.toFun
      (Quotient.mk (congruenceValue S E A.val.Carrier).toSetoid t) =
      TermSyntaxSpec.evalValue A.val.algebra id t

def ComparisonMapType : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) {A B : objectValue.{u, u} S E} (f : A ⟶ B),
    ((comparisonValue S E).map f).f = (forgetValue S E).map f

def RecoversOperationsType : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (A : objectValue.{u, u} S E),
    algebraValue S E ((comparisonValue S E).obj A) = A.val.algebra

def ComparisonIsEquivalenceType : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)), (comparisonValue S E).IsEquivalence

/-- The canonical comparison has an inverse given by the recovered operations. Both
functors commute with forgetting, and the unit and counit are identities on the carrier. -/
def EquivalenceOverSetType : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)),
    ∃ e : objectValue.{u, u} S E ≌ (monadValue S E).Algebra,
      e.functor = comparisonValue S E ∧
      e.functor ⋙ (monadValue S E).forget = forgetValue S E ∧
      e.inverse ⋙ forgetValue S E = (monadValue S E).forget ∧
      (∀ A, HEq (e.inverse.obj A).val.algebra (algebraValue S E A)) ∧
      (∀ A, HEq ((forgetValue S E).map (e.unitIso.hom.app A)) (𝟙 ((forgetValue S E).obj A))) ∧
      (∀ A, HEq ((e.counitIso.hom.app A).f) (𝟙 A.A))

end UniversalAlgebra.TermMonadAlgebraEquivalenceSpec

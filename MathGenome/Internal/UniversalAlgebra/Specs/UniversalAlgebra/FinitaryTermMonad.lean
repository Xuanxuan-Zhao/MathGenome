import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Monad.Adjunction
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FreeEquationalSetAlgebra

universe u

namespace UniversalAlgebra.FinitaryTermMonadSpec

open CategoryTheory CategoryTheory.Limits
open ContextualTermQuotientSpec (Equation congruenceValue termsValue)
open EquationalSetAlgebraSpec (forgetValue)
open FreeEquationalSetAlgebraSpec (adjunctionValue freeFunctorValue freeObjectValue liftValue)

local instance (S : Signature.{u}) (E : Set (Equation S)) :
    Category (EquationalSetAlgebraSpec.objectValue.{u, u} S E) :=
  EquationalSetAlgebraSpec.categoryValue S E

def MonadType := ∀ (S : Signature.{u}), Set (Equation S) → Monad (Type u)

def monadValue : MonadType.{u} := fun S E => (adjunctionValue S E).toMonad

def UnderlyingFunctor : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)),
    (monadValue S E).toFunctor = freeFunctorValue S E ⋙ forgetValue S E

def ObjectOnSets : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u),
    (monadValue S E).obj X = termsValue S E X

def MapOnClasses : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X Y : Type u)
    (f : X ⟶ Y) (t : Term S X),
    ((monadValue S E).map f).hom.toFun
        (Quotient.mk (congruenceValue S E X).toSetoid t) =
      Quotient.mk (congruenceValue S E Y).toSetoid (SubstitutionSpec.renameValue f.hom.toFun t)

def UnitOnElements : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u) (x : X),
    ((monadValue S E).η.app X).hom.toFun x =
      Quotient.mk (congruenceValue S E X).toSetoid (Term.var x)

/-- Multiplication is the underlying map of the free extension of the identity assignment. -/
def MulIsFreeLift : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u),
    (monadValue S E).μ.app X =
      (forgetValue S E).map (liftValue S E (termsValue S E X) (freeObjectValue S E X) id)

def MulOnClasses : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)) (X : Type u)
    (t : Term S (termsValue S E X)),
    ((monadValue S E).μ.app X).hom.toFun
        (Quotient.mk (congruenceValue S E (termsValue S E X)).toSetoid t) =
      TermSyntaxSpec.evalValue (freeObjectValue S E X).val.algebra id t

def PreservesSmallFilteredColimits : Prop :=
  ∀ (S : Signature.{u}) (E : Set (Equation S)),
    PreservesFilteredColimitsOfSize.{u, u} (monadValue S E).toFunctor

end UniversalAlgebra.FinitaryTermMonadSpec

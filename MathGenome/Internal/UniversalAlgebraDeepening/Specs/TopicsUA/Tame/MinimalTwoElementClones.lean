import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.CloneSections
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.PolynomialTypes
import Mathlib.SetTheory.Cardinal.Finite

/-! The essentially unary and two-element cases of TC09. -/

universe s u

namespace TopicsUA.Tame.MinimalTwoElementClonesSpec

open UniversalAlgebra LocalPolynomialsSpec CloneSectionsSpec PolynomialTypesSpec

def EssentiallyUnaryType1Type : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    minimalPolynomialAlgebraValue M →
    (∀ (n : Nat) (f : (Fin n → A) → A), isPolynomialValue M f →
      ∀ i j : Fin n, essentialCoordinateValue f i → essentialCoordinateValue f j → i = j) →
    polynomialType1Value M

def TwoElementClassificationType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    minimalPolynomialAlgebraValue M → Nat.card A = 2 →
    polynomialType1Value M ∨ polynomialType2Value M ∨ polynomialType3Value M ∨
      polynomialType4Value M ∨ polynomialType5Value M

end TopicsUA.Tame.MinimalTwoElementClonesSpec

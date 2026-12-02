import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.PolynomialTypes
import Mathlib.Data.Fin.VecNotation

/-! The classification of finite minimal algebras (TC09). -/

universe s u

namespace TopicsUA.Tame.MinimalClassificationSpec

open UniversalAlgebra PolynomialTypesSpec

/-- The unique index records the type in the source's order, starting at index zero. -/
def ClassifyFiniteMinimalAlgebraType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    minimalPolynomialAlgebraValue M →
    ∃! i : Fin 5,
      ![polynomialType1Value M, polynomialType2Value M, polynomialType3Value M,
        polynomialType4Value M, polynomialType5Value M] i

end TopicsUA.Tame.MinimalClassificationSpec

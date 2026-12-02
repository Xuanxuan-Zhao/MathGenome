import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! The polynomially complete quotient part of ZF01. -/

namespace TopicsUA.CSP.PolynomialQuotientClassesSpec

open UniversalAlgebra

universe u

def polynomialQuotientClassIsPCStep : Prop :=
  ∀ {A : Type u} [Finite A] {m : ℕ} {w : (Fin m → A) → A}
    (σ : Congruence (OperationIdentitiesSpec.algebra w)),
    OperationIdentitiesSpec.specialWNU w →
    CentersSpec.noProperBinaryAbsorber (OperationIdentitiesSpec.algebra w) →
    CentersSpec.noProperCenter (OperationIdentitiesSpec.algebra w) () →
    Nontrivial (Quotient σ.toSetoid) →
    CentersSpec.polynomiallyComplete σ.quotientAlgebra →
    ∀ q : Quotient σ.toSetoid,
      Strong.StepsSpec.isStep () (.PC σ) (σ.quotientMap ⁻¹' {q}) Set.univ

end TopicsUA.CSP.PolynomialQuotientClassesSpec

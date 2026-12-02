import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.LeastLinearQuotient
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PolynomialQuotientClasses

/-! ZF01, compatibility of the nonlinear and linear domain choices. -/

namespace TopicsUA.CSP.DomainChoiceCompatibilitySpec

open UniversalAlgebra Strong.StepsSpec

universe u

/-- The two domain choices for a finite nonempty domain with the designated
special weak near-unanimity operation. The linear kernel is the intersection
from `LeastLinearQuotientSpec.leastLinearCongruence`. The prime-field
product may be empty. -/
def domainChoiceCompatibility : Prop :=
  ∀ {m : ℕ} {A : Type u} [Finite A] [Nonempty A] (w : (Fin m → A) → A),
    OperationIdentitiesSpec.specialWNU w →
    (∀ (σ : Congruence (OperationIdentitiesSpec.algebra w)),
      CentersSpec.noProperBinaryAbsorber (OperationIdentitiesSpec.algebra w) →
      CentersSpec.noProperCenter (OperationIdentitiesSpec.algebra w) () →
      Nontrivial (Quotient σ.toSetoid) →
      CentersSpec.polynomiallyComplete σ.quotientAlgebra →
      ∀ q : Quotient σ.toSetoid,
        isStep () (.PC σ) (σ.quotientMap ⁻¹' {q}) Set.univ) ∧
    (∀ (θ : Congruence (OperationIdentitiesSpec.algebra w)) (a : A),
      dividingStep () .L θ {b | θ a b} Set.univ ↔
        linear θ ∧ leastExtension θ = Set.univ) ∧
    IsLeast {θ : Congruence (OperationIdentitiesSpec.algebra w) |
      LeastLinearQuotientSpec.primeProductSum θ.quotientAlgebra}
      (LeastLinearQuotientSpec.leastLinearCongruence w) ∧
    (∀ a : A,
      let C : Set A := {b | LeastLinearQuotientSpec.leastLinearCongruence w a b}
      isWeakStep (M := OperationIdentitiesSpec.algebra w) () (.multiple .L) C Set.univ ∧
        ∀ D : Set A,
          isWeakStep (M := OperationIdentitiesSpec.algebra w) () (.multiple .L) D Set.univ →
          D ⊆ C → D = C)

end TopicsUA.CSP.DomainChoiceCompatibilitySpec

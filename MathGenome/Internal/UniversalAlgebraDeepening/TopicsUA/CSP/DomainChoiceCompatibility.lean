import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.DomainChoiceCompatibility
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.LeastLinearQuotient
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PolynomialQuotientClasses

/-! ZF01, compatibility of the nonlinear and linear domain choices. -/

namespace TopicsUA.CSP

universe u

/-- The polynomial quotient classes give strong PC steps. The intersection of
the full-cover linear congruences gives the least prime-field product quotient
and its classes are minimal multiple linear restrictions. -/
theorem domainChoiceCompatibility : DomainChoiceCompatibilitySpec.domainChoiceCompatibility.{u} := by
  intro m A _ _ w hw
  exact ⟨fun σ => polynomialQuotientClass_isPCStep (w := w) σ hw,
    fun θ a => fullCoverLinearClass (w := w) θ a hw,
    isLeastPrimeLinearQuotient w hw,
    fun a => minimalMLClass (w := w) a hw⟩

end TopicsUA.CSP

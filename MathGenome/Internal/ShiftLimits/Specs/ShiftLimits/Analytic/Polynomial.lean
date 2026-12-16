import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticCoefficients
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSeries

namespace ShiftLimits.Analytic.PolynomialSpec

open OrdinaryV89 (sexticRadius)
open OrdinaryV89.SexticSeriesSpec

/-- The weighted coefficient norm is submultiplicative on complex polynomials. -/
def coeffNormMulStatement : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (P Q : Polynomial ℂ),
    coeffNorm r ((P * Q : Polynomial ℂ) : PowerSeries ℂ) ≤
      coeffNorm r (P : PowerSeries ℂ) * coeffNorm r (Q : PowerSeries ℂ)

/-- Appendix B, Lemma B.2, at the radius `exp (10⁻⁶)`. -/
def polynomialTestStatement : Prop :=
  ∀ (P Q : Polynomial ℂ),
    ∀ (hP : PowerSeries.constantCoeff (P : PowerSeries ℂ) = 1),
    PowerSeries.constantCoeff (Q : PowerSeries ℂ) = 1 →
    coeffNorm sexticRadius ((1 - P * Q : Polynomial ℂ) : PowerSeries ℂ) < 1 →
    PowerSeries.constantCoeff (formalLog (P : PowerSeries ℂ) hP) = 0 ∧
      ∀ m : ℕ, 1 ≤ m →
        sexticRadius ^ m * ‖PowerSeries.coeff m (formalLog (P : PowerSeries ℂ) hP)‖ ≤
          2 * Real.log (coeffNorm sexticRadius (P : PowerSeries ℂ))

end ShiftLimits.Analytic.PolynomialSpec

import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.Polynomial
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticPolynomial
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTruncation
import Batteries.Tactic.OpenPrivate

namespace ShiftLimits.Analytic.Polynomial

open OrdinaryV89 (sexticRadius)
open OrdinaryV89.SexticSeriesSpec

open private norm_mul_le
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticTruncation

/-- Apply the coefficient convolution bound to the finitely supported coefficients. -/
theorem coeffNorm_mul_le : PolynomialSpec.coeffNormMulStatement := by
  intro r hr P Q
  rw [Polynomial.coe_mul]
  exact (norm_mul_le (OrdinaryV89.SexticSeries.hasFiniteCoeffNorm_polynomial hr P)
    (OrdinaryV89.SexticSeries.hasFiniteCoeffNorm_polynomial hr Q)).2

theorem polynomialTest : PolynomialSpec.polynomialTestStatement :=
  OrdinaryV89.SexticPolynomial.polynomialTest sexticRadius (Real.exp_pos _)

end ShiftLimits.Analytic.Polynomial

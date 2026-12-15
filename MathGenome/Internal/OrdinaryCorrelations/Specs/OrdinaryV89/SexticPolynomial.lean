import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSeries

/-! The polynomial test (Appendix B, Lemma B.2), for an arbitrary positive radius.
In particular the radius can be specialized to `OrdinaryV89.sexticRadius`. -/

namespace OrdinaryV89.SexticPolynomialSpec

open SexticSeriesSpec

/-- A polynomial with normalized constant term and an approximate polynomial inverse
satisfies the logarithmic coefficient bound at every positive degree. -/
def polynomialTest : Prop :=
  ∀ (r : ℝ), 0 < r → ∀ (P Q : Polynomial ℂ),
    ∀ (hP : PowerSeries.constantCoeff (P : PowerSeries ℂ) = 1),
    PowerSeries.constantCoeff (Q : PowerSeries ℂ) = 1 →
    coeffNorm r (↑(1 - P * Q : Polynomial ℂ) : PowerSeries ℂ) < 1 →
    PowerSeries.constantCoeff (formalLog (P : PowerSeries ℂ) hP) = 0 ∧
      ∀ m : ℕ, 1 ≤ m →
        r ^ m * ‖PowerSeries.coeff m (formalLog (P : PowerSeries ℂ) hP)‖ ≤
          2 * Real.log (coeffNorm r (P : PowerSeries ℂ))

end OrdinaryV89.SexticPolynomialSpec

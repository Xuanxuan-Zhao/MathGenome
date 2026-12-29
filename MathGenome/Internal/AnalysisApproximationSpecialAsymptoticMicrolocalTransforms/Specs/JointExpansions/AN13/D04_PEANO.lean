import MathGenome.Internal.NumericalAnalysis.NumAnalysis206.Quadrature.PeanoKernel

open Set NumAnalysis206.Approximation NumAnalysis206.Quadrature

namespace Specs.JointExpansions.AN13

/-- Theorem 10.2. The jet specifies derivatives within the closed interval,
and the final polynomial is the restriction of x ↦ x^r / r!. -/
def classicalPeano : Prop :=
  ∀ {a b : ℝ} {r : ℕ} (L : IntervalSpace a b →L[ℝ] ℝ),
    a < b → 2 ≤ r → AnnihilatesPolynomials L r →
    Continuous (peanoKernel L r) ∧
    (∀ {f : ℝ → ℝ} {D : ℕ → ℝ → ℝ} (hD : IntervalJet a b r f D),
      L (PeanoKernelSpec.functionValue hD) = ∫ t in a..b, peanoKernel L r t * D r t) ∧
    (((∀ t ∈ Icc a b, 0 ≤ peanoKernel L r t) ∨
      (∀ t ∈ Icc a b, peanoKernel L r t ≤ 0)) →
      (∫ t in a..b, |peanoKernel L r t|) =
        |L (intervalPolynomial (Polynomial.C ((r.factorial : ℝ)⁻¹) * Polynomial.X ^ r))|)

end Specs.JointExpansions.AN13

import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.LebesgueKComparison

/-! The real interpolation of two Lebesgue spaces (Theorem 8.7). -/

open MeasureTheory
open scoped ENNReal NNReal

namespace AN06.Interpolation.RealLebesgueInterpolationSpec

open RearrangementSpec
set_option linter.checkUnivs false

abbrev RealLebesgueInterpolationSizeType :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
    Measure X → ℝ≥0∞ → ℝ≥0∞ → ℝ → ℝ≥0∞ → (X → E) → ℝ≥0∞

/-- The extended real interpolation expression on the Lebesgue couple. -/
noncomputable def realLebesgueInterpolationSizeValue {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] (μ : Measure X) (p₀ p₁ : ℝ≥0∞) (θ : ℝ) (r : ℝ≥0∞)
    (f : X → E) : ℝ≥0∞ :=
  halfLineNormValue r (fun t => ENNReal.ofReal t ^ (-θ) * lebesgueKValue μ p₀ p₁ f t)

/-- Two-sided comparison with constants depending only on the exponents, and
the resulting equality of spaces on a.e. strongly measurable representatives.
In the reciprocal exponent formula, infinity has reciprocal zero. -/
def RealLebesgueInterpolation : Prop :=
  ∀ {p₀ p₁ : ℝ≥0∞} {θ p : ℝ} {r : ℝ≥0∞},
    1 ≤ p₀ → p₀ < p₁ → 0 < θ → θ < 1 →
    1 / p = (1 - θ) * p₀.toReal⁻¹ + θ * p₁.toReal⁻¹ → 1 ≤ r →
    ∃ A B : ℝ≥0, 0 < A ∧ 0 < B ∧
      ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
        {μ : Measure X} [SigmaFinite μ] {f : X → E},
        AEStronglyMeasurable f μ →
        lorentzSizeValue μ p r f ≤
          (A : ℝ≥0∞) * realLebesgueInterpolationSizeValue μ p₀ p₁ θ r f ∧
        realLebesgueInterpolationSizeValue μ p₀ p₁ θ r f ≤
          (B : ℝ≥0∞) * lorentzSizeValue μ p r f ∧
        (lorentzSizeValue μ p r f < ∞ ↔
          memLebesgueSumValue μ p₀ p₁ f ∧ realLebesgueInterpolationSizeValue μ p₀ p₁ θ r f < ∞)

end AN06.Interpolation.RealLebesgueInterpolationSpec

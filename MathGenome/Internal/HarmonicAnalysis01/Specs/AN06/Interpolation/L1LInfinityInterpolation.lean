import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.ExactK

/-! AN06-C04-03, real interpolation for the couple `(L¹, L∞)`. -/

open MeasureTheory Set
open scoped ENNReal

namespace AN06.Interpolation.L1LInfinityInterpolationSpec

open RearrangementSpec

set_option linter.checkUnivs false in
abbrev InterpolationSizeType := ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E],
  Measure X → ℝ → ℝ≥0∞ → (X → E) → ℝ≥0∞

/-- The extended real interpolation norm expression for the couple `(L¹, L∞)`. -/
noncomputable def interpolationSizeValue : InterpolationSizeType :=
  fun μ θ q f => halfLineNormValue q (fun t => ENNReal.ofReal t ^ (-θ) *
    lebesgueKValue μ 1 ∞ f t)

/-- The exact K-functional formula and the two-sided comparison with the Lorentz expression.
Both bounds use the extended norms and include the exponent `q = ∞`. -/
def L1LInfinityInterpolation : Prop :=
  ∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure X} {f : X → E}, memLebesgueSumValue μ 1 ∞ f →
    (∀ ⦃t : ℝ⦄, 0 < t →
      lebesgueKValue μ 1 ∞ f t =
        ∫⁻ s in Ioo (0 : ℝ) t, rearrangementValue μ f s ∂volume) ∧
    (∀ ⦃θ p : ℝ⦄ ⦃q : ℝ≥0∞⦄, 0 < θ → θ < 1 → 1 / p = 1 - θ → 1 ≤ q →
      lorentzSizeValue μ p q f ≤ interpolationSizeValue μ θ q f ∧
      interpolationSizeValue μ θ q f ≤ ENNReal.ofReal θ⁻¹ * lorentzSizeValue μ p q f)

end AN06.Interpolation.L1LInfinityInterpolationSpec

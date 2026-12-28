import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory

namespace Specs.FourVolumeAnalysis.AN02

/-- AN02-D02-07. We take any extension of the family outside U.
Since U is open at p₀, the derivatives depend only on values in U. -/
def dominatedFDerivAt_integral : Prop :=
  ∀ {S : Type*} [MeasurableSpace S] (μ : Measure S)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (U : Set P) (p₀ : P) (f : P → S → Y) (L : S → P →L[ℝ] Y) (M : S → ℝ),
    IsOpen U → p₀ ∈ U →
    AEStronglyMeasurable L μ →
    (∀ p ∈ U, AEStronglyMeasurable (f p) μ) →
    Integrable (f p₀) μ → Integrable M μ →
    (∀ᵐ s ∂μ, 0 ≤ M s ∧ HasFDerivAt (fun p => f p s) (L s) p₀ ∧
      ∀ p ∈ U, ‖f p s - f p₀ s‖ ≤ M s * ‖p - p₀‖) →
    (∀ p ∈ U, Integrable (f p) μ) ∧ Integrable L μ ∧
      HasFDerivAt (fun p => ∫ s, f p s ∂μ) (∫ s, L s ∂μ) p₀

end Specs.FourVolumeAnalysis.AN02

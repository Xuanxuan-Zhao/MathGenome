import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.DaubechiesFilterBank

open MeasureTheory Set

namespace Specs.AN06.Wavelets.Daubechies

open _root_.AN06.Wavelets (L2)
open _root_.AN06.Wavelets.Specs (IsMultiresolution IsWavelet dyadicTranslate)

/-- The four-coefficient Daubechies system, with its continuous real representatives,
the two filter equations, the vanishing moments, and the normalized wavelet basis.
The scaling function's continuity and support are part of `IsScalingFunction`. -/
def compactlySupportedDaubechiesType : Prop :=
  ∃ (φ : ℝ → ℝ) (hφ : IsScalingFunction φ),
    let ψ := wavelet φ
    let V := scalingSpace φ hφ
    let φ₂ := scalingL2 φ hφ
    let ψ₂ := waveletL2 φ hφ
    ((φ₂ : ℝ → ℂ) =ᵐ[volume] fun x => (φ x : ℂ)) ∧
    ((ψ₂ : ℝ → ℂ) =ᵐ[volume] fun x => (ψ x : ℂ)) ∧
    Continuous ψ ∧ Function.support ψ ⊆ Icc 0 3 ∧
    (∀ t : ℝ, transform φ (2 * t) = m₀ t * transform φ t ∧
      transform ψ (2 * t) = m₁ t * transform φ t) ∧
    IsMultiresolution V φ₂ ∧ IsWavelet V ψ₂ ∧
    Integrable ψ ∧ Integrable (fun x => x * ψ x) ∧
    (∫ x, ψ x) = 0 ∧ (∫ x, x * ψ x) = 0 ∧
    ∃ b : HilbertBasis (ℤ × ℤ) ℂ L2, ∀ j k : ℤ, b (j, k) = dyadicTranslate j k ψ₂

end Specs.AN06.Wavelets.Daubechies

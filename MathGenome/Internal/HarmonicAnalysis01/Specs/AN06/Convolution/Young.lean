import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.Definitions

open MeasureTheory
open scoped ENNReal
open Specs.AN06.Fourier (Euclidean)

namespace Specs.AN06.Convolution

/-- Young's inequality for Lebesgue representatives, with absolute existence
of the convolution almost everywhere. -/
def youngType : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜], 0 < d →
    ∀ (p q r : ℝ≥0∞), 1 ≤ p → 1 ≤ q → 1 ≤ r → 1 + r⁻¹ = p⁻¹ + q⁻¹ →
    ∀ (f g : Euclidean d → 𝕜), MemLp f p volume → MemLp g q volume →
      (∀ᵐ x ∂volume, convolutionExistsAt f g x) ∧
      MemLp (convolution f g) r volume ∧
      eLpNorm (convolution f g) r volume ≤ eLpNorm f p volume * eLpNorm g q volume

/-- At the infinite output exponent, Hölder bounds the absolute integral at
every point for the translated representatives. -/
def youngTopType : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜], 0 < d →
    ∀ (p q : ℝ≥0∞), 1 ≤ p → 1 ≤ q → p⁻¹ + q⁻¹ = 1 →
    ∀ (f g : Euclidean d → 𝕜), MemLp f p volume → MemLp g q volume →
    ∀ x : Euclidean d,
      convolutionExistsAt f g x ∧
      ‖convolution f g x‖ₑ ≤ (∫⁻ y, ‖f y * g (x - y)‖ₑ ∂volume) ∧
      (∫⁻ y, ‖f y * g (x - y)‖ₑ ∂volume) ≤ eLpNorm f p volume * eLpNorm g q volume

end Specs.AN06.Convolution

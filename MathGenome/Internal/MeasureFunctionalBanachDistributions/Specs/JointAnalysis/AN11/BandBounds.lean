import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C06_01
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.CutoffEquivalence

noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Specs.AN06.Fourier Specs.FourierAN06.Scales
namespace Specs.JointAnalysis.AN11.BandBounds
variable {d r : ℕ}

/-- Ordered partials count each multi-index with its multinomial multiplicity. -/
def monomial (w : Fin r → Fin d) (ξ : Euclidean d) : ℂ :=
  ∏ i, (2 * (Real.pi : ℂ) * Complex.I * (ξ (w i) : ℂ))

/-- Distributional partial in the paper's Fourier convention. -/
def partialD (w : Fin r → Fin d) := Tempered.multiplier (monomial w)

def bernsteinType : Prop :=
  ∀ {d r : ℕ} (R : ℝ), 0 < R → ∃ C : ℝ≥0∞, C ≠ ∞ ∧
    ∀ (l : ℕ) (w : Fin r → Fin d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
      (g : Lp ℂ p (volume : Measure (Euclidean d))),
    FrequencySupported (Tempered.regularLp g) {ξ | ‖ξ‖ ≤ R * 2^l} →
    ∃ h : Lp ℂ p (volume : Measure (Euclidean d)),
      Tempered.regularLp h = partialD w (Tempered.regularLp g) ∧
      eLpNorm h p volume ≤ C * ENNReal.ofReal (((2:ℝ)^l) ^ r) * eLpNorm g p volume

/-- The compact multipliers act by convolution with their inverse transforms.
The scale factor is pulled outside each convolution. -/
def annularType : Prop :=
  ∀ {d : ℕ} (a : AnnularSymbol d) (r : ℕ),
    ∃ K : (Fin r → Fin d) → CompactSymbol d, ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      ∀ (l : ℕ), 1 ≤ l →
      (∀ w, ENNReal.ofReal (((2:ℝ)^l)⁻¹ ^ r) *
        eLpNorm (cutoffKernel ((K w).dyadicDilate l)) 1 volume ≤
        C * ENNReal.ofReal (((2:ℝ)^l)⁻¹ ^ r)) ∧
      ∀ T : Tempered.Distribution d,
      blockFun (a.toCompactSymbol.dyadicDilate l) T =
        ∑ w, (((2:ℝ)^l)⁻¹ ^ r) • blockFun ((K w).dyadicDilate l) (partialD w T)

def reverseType : Prop :=
  ∀ {d : ℕ} (a : AnnularSymbol d) (r : ℕ),
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (l : ℕ), 1 ≤ l →
      ∀ (T : Tempered.Distribution d) (p : ℝ≥0∞), 1 ≤ p →
      eLpNorm (blockFun (a.toCompactSymbol.dyadicDilate l) T) p volume ≤
        C * ENNReal.ofReal (((2:ℝ)^l)⁻¹ ^ r) *
          ∑ w : Fin r → Fin d, eLpNorm
            (blockFun (a.toCompactSymbol.dyadicDilate l) (partialD w T)) p volume
end Specs.JointAnalysis.AN11.BandBounds

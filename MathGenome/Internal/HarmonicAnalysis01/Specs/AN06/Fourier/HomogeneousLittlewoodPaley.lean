import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.HomogeneousProjections

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.AN06.Fourier.HomogeneousLittlewoodPaley

open Specs.AN06.Fourier (Euclidean)
open Specs.AN06.Fourier.HomogeneousProjections (Cutoff blockKernel)
open Specs.AN06.Convolution (convolution convolutionExistsAt)

noncomputable section

def squareFunctionType : Type :=
  ∀ {d : ℕ}, (Euclidean d → ℝ) → (Euclidean d → ℂ) → Euclidean d → ℝ≥0∞

/-- The square function of the paper's convolution projections over all integer scales.
It takes the value `∞` where the sum of squared magnitudes diverges. -/
def squareFunction : squareFunctionType := fun χ f x =>
  (∑' j : ℤ, ‖convolution (blockKernel χ j) f x‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ)

/-- AN06-C06-03. The same positive finite constant and its reciprocal bound the
norm of the full square function, uniformly in the input. -/
def littlewoodPaleyType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ χ : Euclidean d → ℝ, Cutoff χ →
    ∀ p : ℝ, 1 < p → ∃ C : ℝ≥0, 0 < C ∧
      ∀ f : Euclidean d → ℂ, MemLp f (ENNReal.ofReal p) volume →
        let S := squareFunction χ f
        let s := fun x => (S x).toReal
        (∀ᵐ x ∂volume, ∀ j : ℤ, convolutionExistsAt (blockKernel χ j) f x) ∧
        AEMeasurable S volume ∧
        (∀ᵐ x ∂volume, S x < ∞) ∧
        MemLp s (ENNReal.ofReal p) volume ∧
        (C : ℝ≥0∞)⁻¹ * eLpNorm f (ENNReal.ofReal p) volume ≤
          eLpNorm s (ENNReal.ofReal p) volume ∧
        eLpNorm s (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞) *
          eLpNorm f (ENNReal.ofReal p) volume

end

end Specs.AN06.Fourier.HomogeneousLittlewoodPaley

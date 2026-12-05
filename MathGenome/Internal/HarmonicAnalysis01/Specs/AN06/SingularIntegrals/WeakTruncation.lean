import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.TruncationRealization
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Rearrangement

/-!
# Weak endpoint for maximal radial truncations

The weak truncation conclusion of AN-06, Theorem 2.4, for the same radial
integrals on every representative of an L¹ function.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.AN06.SingularIntegrals

open Specs.AN06.Fourier (Euclidean)

/-- Rescaling the distribution levels of the modulus raised to a power. -/
def weakSizeNormRpowType : Prop :=
  ∀ {X : Type} [MeasurableSpace X] (μ : Measure X) (g : X → ℂ)
    (δ : ℝ), 0 < δ → δ < 1 →
    _root_.AN06.Interpolation.RearrangementSpec.weakSizeValue μ (1 / δ)
      (fun x => (↑(‖g x‖ ^ δ) : ℂ)) =
      (_root_.AN06.Interpolation.RearrangementSpec.weakSizeValue μ 1 g) ^ δ

/-- The finite weak (1,1) constant is uniform over inputs and levels. The
supremum is over all positive real radii, with absolutely integrable cutoffs. -/
def maximalTruncationWeakOneType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0),
    StandardKernel T K α A →
    ∃ C : ℝ≥0, ∀ (f : Euclidean d → ℂ), MemLp f 1 volume →
      Measurable (maximalTruncation K f) ∧
      (∀ (ε : ℝ), 0 < ε → ∀ x,
        IntegrableOn (fun y => K x y * f y) {y | ε < ‖x - y‖} volume) ∧
      ∀ (t : ℝ), 0 < t →
        volume {x | ENNReal.ofReal t < maximalTruncation K f x} ≤
          (C : ℝ≥0∞) * eLpNorm f 1 volume / ENNReal.ofReal t

end Specs.AN06.SingularIntegrals

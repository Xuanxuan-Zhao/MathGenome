import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.ConvolutionData

/-! The two assertions of AN-06, Theorem 2.1. -/

open scoped NNReal

namespace Specs.AN06.SingularIntegrals

open Specs.AN06.Fourier (Euclidean coordinateBasis)

noncomputable section

/-- Weak and strong extensions with agreement on their common domains.
The bounds depend only on the dimension, the difference bound, the original
operator norm, and (for the strong bounds) the exponent. -/
def fullExtensionType : Prop :=
  ∃ (C₁ : ℕ → ℝ≥0 → ℝ≥0 → ℝ≥0)
    (C : ℕ → Exponent → ℝ≥0 → ℝ≥0 → ℝ≥0),
    ∀ (d : ℕ), 0 < d → ∀ (T : Operator d) (K : Euclidean d → ℂ) (A : ℝ≥0),
      KernelHypotheses T K A →
      ∃ (S : Extension d) (R : ∀ p : Exponent, StrongOperator d p),
        Compatible T S ∧ WeakBound S (C₁ d A ‖T‖₊) ∧
        (∀ p, ‖R p‖ ≤ C d p A ‖T‖₊) ∧ (∀ p, Agrees T p (R p)) ∧
        PairwiseCompatible R ∧ EndpointCompatible S R

/-- The decay of the Euclidean length of the coordinate gradient implies the
integral difference condition. -/
def smoothDifferenceType : Prop :=
  ∃ C : ℕ → ℝ≥0, ∀ (d : ℕ), 0 < d → ∀ (K : Euclidean d → ℂ) (B : ℝ≥0),
    ContDiffOn ℝ 1 K ({0}ᶜ : Set (Euclidean d)) →
    (∀ z ≠ 0, Real.sqrt (∑ j : Fin d, ‖fderiv ℝ K z (coordinateBasis d j)‖ ^ 2) ≤
      (B : ℝ) / ‖z‖ ^ (d + 1)) →
    DifferenceBound K (C d * B)

end

end Specs.AN06.SingularIntegrals

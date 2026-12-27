import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_BASIS
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.SchauderHaar

open ExpandedFA.P1 MeasureTheory
open scoped ENNReal unitInterval
universe u

namespace JointAnalysis.AN08.Bases.Spec

/-- AN08-C04-HAAR. The first N terms include partial dyadic levels. -/
def dyadicBasesType : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜],
    (IsSchauderBasisValue (𝕜 := 𝕜) (SchauderHatBasis.Spec.basis 𝕜) ∧
      ¬ IsUnconditionalBasisValue (𝕜 := 𝕜) (SchauderHatBasis.Spec.basis 𝕜)) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
      ∃ h : IsSchauderBasisValue (𝕜 := 𝕜) (HaarBasis.Spec.haarLp 𝕜 p),
        ∀ (N : ℕ) (f : Lp 𝕜 p (volume : Measure I)), ‖initialSumValue h N f‖ ≤ ‖f‖) ∧
    (¬ IsUnconditionalBasisValue (𝕜 := 𝕜) (HaarBasis.Spec.haarLp 𝕜 1)) ∧
    (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], 1 < p → p ≠ ∞ →
      IsUnconditionalBasisValue (𝕜 := 𝕜) (HaarBasis.Spec.haarLp 𝕜 p))

end JointAnalysis.AN08.Bases.Spec

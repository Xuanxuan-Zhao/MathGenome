import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFokkerPlanck
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
open scoped ContDiff

namespace A056.OTFPTestsSpec

def equivalence : Prop :=
  ∀ {n : ℕ} {V : E n → ℝ} {μ : ℝ → ProbabilityMeasure (E n)},
    ContDiff ℝ 1 V → ContinuousOn μ (Ici 0) →
    (IsFokkerPlanckSolution V (μ 0) μ ↔
      ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        ∀ t : ℝ, 0 ≤ t →
          (∫ x, φ x ∂(μ t : Measure (E n))) - (∫ x, φ x ∂(μ 0 : Measure (E n))) =
            ∫ s in (0 : ℝ)..t, ∫ x, fpGenerator V φ x ∂(μ s : Measure (E n)))

end A056.OTFPTestsSpec

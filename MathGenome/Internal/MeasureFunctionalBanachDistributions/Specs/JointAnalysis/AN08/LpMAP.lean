import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_06
import Mathlib.MeasureTheory.Function.LpSpace.Basic

namespace JointAnalysis.AN08.Specs
open MeasureTheory
open scoped ENNReal
universe u v

def lpMAP : Prop :=
  ∀ (𝕜 : Type u) [RCLike 𝕜] (Ω : Type v) [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
      HasMetricApproximationProperty 𝕜 (Lp 𝕜 p μ)

end JointAnalysis.AN08.Specs

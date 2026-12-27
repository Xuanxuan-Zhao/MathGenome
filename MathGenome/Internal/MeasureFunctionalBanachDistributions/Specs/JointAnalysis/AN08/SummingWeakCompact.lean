import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_05
import Mathlib.Analysis.Normed.Module.WeakDual

namespace JointAnalysis.AN08.Summing.Spec
universe u v

/-- AN08-D03-11, weak compactness in the sense of AN08-D03-02. -/
def weakCompactType : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type u} {Y : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {p : ℝ}, 1 ≤ p → ∀ T : X →L[𝕜] Y, AbsolutelySumming p T →
      IsCompact (closure (toWeakSpace 𝕜 Y '' (T '' Metric.closedBall (0 : X) 1)))

end JointAnalysis.AN08.Summing.Spec

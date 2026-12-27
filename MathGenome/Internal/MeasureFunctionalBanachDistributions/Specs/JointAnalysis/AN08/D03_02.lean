import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakModels

namespace JointAnalysis.AN08.Specs
universe k x y

/-- AN08-D03-02, with the weak closure taken in the native weak space. -/
def threeIdeals : Prop :=
  ∀ (𝕜 : Type k) [RCLike 𝕜], ∃ A K W : IdealFamily.{k,x,y} 𝕜,
    IsBanachOperatorIdeal A ∧ IsBanachOperatorIdeal K ∧ IsBanachOperatorIdeal W ∧
    ∀ (X : Type x) (Y : Type y)
      [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
      (A X Y).space = approximable 𝕜 X Y ∧
      (∀ T : X →L[𝕜] Y, T ∈ (K X Y).space ↔
        IsCompact (closure (T '' Metric.closedBall (0 : X) 1))) ∧
      (∀ T : X →L[𝕜] Y, T ∈ (W X Y).space ↔
        IsCompact (closure (toWeakSpace 𝕜 Y '' (T '' Metric.closedBall (0 : X) 1)))) ∧
      (∀ T, (A X Y).α T = ‖T.val‖) ∧
      (∀ T, (K X Y).α T = ‖T.val‖) ∧
      (∀ T, (W X Y).α T = ‖T.val‖) ∧
      (A X Y).space ≤ (K X Y).space ∧ (K X Y).space ≤ (W X Y).space

end JointAnalysis.AN08.Specs

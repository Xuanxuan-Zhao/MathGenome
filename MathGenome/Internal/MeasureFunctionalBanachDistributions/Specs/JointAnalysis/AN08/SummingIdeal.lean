import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D03_05

namespace JointAnalysis.AN08.Summing.Spec
universe x y

def norm_le_piNormType : Prop :=
  ∀ {𝕜 : Type} [RCLike 𝕜] {X : Type x} {Y : Type y}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    {p : ℝ}, 1 ≤ p → ∀ (T : X →L[𝕜] Y), AbsolutelySumming p T → ‖T‖ ≤ piNorm p T

def summingIdealType : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] {p : ℝ}, 1 ≤ p →
    ∃ I : IdealFamily.{0,x,y} 𝕜, Specs.IsNormedOperatorIdeal I ∧
      ∀ (X : Type x) (Y : Type y)
        [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
        ((I X Y).space : Set (X →L[𝕜] Y)) = operators p ∧
        ∀ T : (I X Y).space, (I X Y).α T = piNorm p T.val

end JointAnalysis.AN08.Summing.Spec

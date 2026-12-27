import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SummingIdeal
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NuclearSumming

namespace JointAnalysis.AN08.Summing.Spec
open Specs.JointAnalysis.AN07 Specs.JointAnalysis.AN08
universe x y

def summingNormsAndInclusionType : Prop :=
  ∀ (𝕜 : Type) [RCLike 𝕜] {p : ℝ}, 1 ≤ p →
    (∃ I : IdealFamily.{0,x,y} 𝕜, Specs.IsBanachOperatorIdeal I ∧
      ∀ (X : Type x) (Y : Type y)
        [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
        [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y],
        ((I X Y).space : Set (X →L[𝕜] Y)) = operators p ∧
        ∀ T : (I X Y).space, (I X Y).α T = piNorm p T.val) ∧
    ∀ {X : Type x} {Y : Type y}
      [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] (T : X →L[𝕜] Y),
      (AbsolutelySumming p T → ‖T‖ ≤ piNorm p T ∧
        ∀ q : ℝ, p ≤ q → AbsolutelySumming q T ∧ piNorm q T ≤ piNorm p T) ∧
      ∀ h : IsNuclearMap T, AbsolutelySumming 1 T ∧ piNorm 1 T ≤ nuclearNorm ⟨T, h⟩

end JointAnalysis.AN08.Summing.Spec

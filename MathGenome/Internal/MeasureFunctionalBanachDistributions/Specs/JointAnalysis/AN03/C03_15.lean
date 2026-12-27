import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C03_12

universe u v w z
namespace Specs.JointAnalysis.AN03.C03_15
open C03_12

def rnp_iso : Prop :=
  ∀ {𝕜 : Type w} [RCLike 𝕜] {E : Type v} {F : Type z}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (_e : E ≃L[𝕜] F),
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
    RNPValue.{v,u} E ↔ RNPValue.{z,u} F

def rnp_closed : Prop :=
  ∀ {𝕜 : Type w} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (Y : Submodule 𝕜 E) (hY : IsClosed (Y : Set E)),
    letI : CompleteSpace Y := hY.isComplete.completeSpace_coe
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    letI : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
    RNPValue.{v,u} E → RNPValue.{v,u} Y

end Specs.JointAnalysis.AN03.C03_15

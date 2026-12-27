import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_01
import Mathlib.Analysis.Normed.Operator.Bilinear

open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.PiLinearizeSpec
open AN07.TensorTopologySpec

/-- The projective universal property with the canonical norm and completion.
Only the range needs to be complete. -/
def linearization : Prop :=
  ∀ (𝕜 X Y Z : Type*) [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [NormedSpace 𝕜 Z] [CompleteSpace Z],
    letI : Norm (Space true 𝕜 X Y) :=
      ⟨value true 𝕜 X Y (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y)⟩
    ∃ (c : NormedSpace.Core 𝕜 (Space true 𝕜 X Y))
      (h : topology true 𝕜 X Y =
        (PseudoEMetricSpace.ofSeminormedSpaceCore c.toCore).toUniformSpace.toTopologicalSpace),
      letI := NormedAddCommGroup.ofCoreReplaceTopology c h
      letI : NormedSpace 𝕜 (Space true 𝕜 X Y) := ⟨fun a x => (c.norm_smul a x).le⟩
      let j : Space true 𝕜 X Y →ₗᵢ[𝕜] C06_01Spec.completedValue true 𝕜 X Y :=
        Completion.toComplₗᵢ
      ∃ e : (X →L[𝕜] Y →L[𝕜] Z) ≃ₗᵢ[𝕜] (C06_01Spec.completedValue true 𝕜 X Y →L[𝕜] Z),
        ∀ b x y, e b (j (x ⊗ₜ[𝕜] y)) = b x y

end JointAnalysis.AN08.PiLinearizeSpec

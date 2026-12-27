import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.FiniteRankTensor

open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.C06_03Spec
open AN07.TensorTopologySpec

universe u v w
def identification : Prop :=
  FiniteRankTensorSpec.identification.{u,v,w} ∧
  ∀ (𝕜 : Type u) (X : Type v) (Y : Type w) [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [CompleteSpace X] [CompleteSpace Y],
    let D := X →L[𝕜] 𝕜
    letI n (b : Bool) : Norm (Space b 𝕜 D Y) :=
      ⟨value b 𝕜 D Y (normSeminorm 𝕜 D) (normSeminorm 𝕜 Y)⟩
    ∃ (c : ∀ b, NormedSpace.Core 𝕜 (Space b 𝕜 D Y))
      (h : ∀ b, topology b 𝕜 D Y =
        (PseudoEMetricSpace.ofSeminormedSpaceCore (c b).toCore).toUniformSpace.toTopologicalSpace),
      letI g (b : Bool) := NormedAddCommGroup.ofCoreReplaceTopology (c b) (h b)
      letI s (b : Bool) : NormedSpace 𝕜 (Space b 𝕜 D Y) := ⟨fun a x => ((c b).norm_smul a x).le⟩
      let E := fun b => Completion (Space b 𝕜 D Y)
      let i : ∀ b, Space b 𝕜 D Y →ₗᵢ[𝕜] E b := fun _ => Completion.toComplₗᵢ
      ∃ (I : E false ≃ₗᵢ[𝕜] Specs.approximable 𝕜 X Y)
        (P : E true →L[𝕜] Specs.approximable 𝕜 X Y),
        (∀ z, ‖P z‖ ≤ ‖z‖) ∧ ∀ u : D ⊗[𝕜] Y,
          (I (i false u)).val = FiniteRankTensorSpec.mapValue 𝕜 X Y u ∧
          (P (i true u)).val = FiniteRankTensorSpec.mapValue 𝕜 X Y u

end JointAnalysis.AN08.C06_03Spec

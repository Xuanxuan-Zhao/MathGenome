import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorMaps

open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.TensorFunctorsSpec
open AN07.TensorTopologySpec

def extensions : Prop :=
  ∀ {𝕜 X Y U V : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup U] [NormedAddCommGroup V]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [NormedSpace 𝕜 U] [NormedSpace 𝕜 V],
    letI n (b : Bool) : Norm (Space b 𝕜 X Y) :=
      ⟨value b 𝕜 X Y (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y)⟩
    letI m (b : Bool) : Norm (Space b 𝕜 U V) :=
      ⟨value b 𝕜 U V (normSeminorm 𝕜 U) (normSeminorm 𝕜 V)⟩
    ∃ (c : ∀ b, NormedSpace.Core 𝕜 (Space b 𝕜 X Y))
      (d : ∀ b, NormedSpace.Core 𝕜 (Space b 𝕜 U V))
      (h : ∀ b, topology b 𝕜 X Y =
        (PseudoEMetricSpace.ofSeminormedSpaceCore (c b).toCore).toUniformSpace.toTopologicalSpace)
      (k : ∀ b, topology b 𝕜 U V =
        (PseudoEMetricSpace.ofSeminormedSpaceCore (d b).toCore).toUniformSpace.toTopologicalSpace),
      letI g (b : Bool) := NormedAddCommGroup.ofCoreReplaceTopology (c b) (h b)
      letI f (b : Bool) := NormedAddCommGroup.ofCoreReplaceTopology (d b) (k b)
      letI s (b : Bool) : NormedSpace 𝕜 (Space b 𝕜 X Y) := ⟨fun a x => ((c b).norm_smul a x).le⟩
      letI t (b : Bool) : NormedSpace 𝕜 (Space b 𝕜 U V) := ⟨fun a x => ((d b).norm_smul a x).le⟩
      let E := fun b => Completion (Space b 𝕜 X Y)
      let F := fun b => Completion (Space b 𝕜 U V)
      let i : ∀ b, Space b 𝕜 X Y →ₗᵢ[𝕜] E b := fun _ => Completion.toComplₗᵢ
      let j : ∀ b, Space b 𝕜 U V →ₗᵢ[𝕜] F b := fun _ => Completion.toComplₗᵢ
      ∃ (P : E true →L[𝕜] E false) (Q : F true →L[𝕜] F false),
        ‖P‖ ≤ 1 ∧ ‖Q‖ ≤ 1 ∧
        (∀ x : X ⊗[𝕜] Y, P (i true x) = i false x) ∧
        (∀ y : U ⊗[𝕜] V, Q (j true y) = j false y) ∧
        ∀ (A : X →L[𝕜] U) (B : Y →L[𝕜] V),
        ∃ T : ∀ b, E b →L[𝕜] F b, (∀ b, ‖T b‖ ≤ ‖A‖ * ‖B‖) ∧
          (∀ b (x : X ⊗[𝕜] Y), T b (i b x) =
            j b (TensorProduct.map A.toLinearMap B.toLinearMap x)) ∧
          Q.comp (T true) = (T false).comp P

end JointAnalysis.AN08.TensorFunctorsSpec

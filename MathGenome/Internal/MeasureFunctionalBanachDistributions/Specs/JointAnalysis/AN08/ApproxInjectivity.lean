import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_05

open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.ApproxInjectivitySpec
open AN07.TensorTopologySpec

/-- AN08-C06-09 (i) implies (ii). The action on the dense algebraic tensor
product uniquely specifies the contraction. -/
def injectivity : Prop :=
  ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X], Specs.HasApproximationProperty 𝕜 X →
  ∀ (Z : Type*) [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] [CompleteSpace Z],
    letI n (b : Bool) : Norm (Space b 𝕜 Z X) :=
      ⟨value b 𝕜 Z X (normSeminorm 𝕜 Z) (normSeminorm 𝕜 X)⟩
    ∃ (c : ∀ b, NormedSpace.Core 𝕜 (Space b 𝕜 Z X))
      (h : ∀ b, topology b 𝕜 Z X =
        (PseudoEMetricSpace.ofSeminormedSpaceCore (c b).toCore).toUniformSpace.toTopologicalSpace),
      letI g (b : Bool) := NormedAddCommGroup.ofCoreReplaceTopology (c b) (h b)
      letI s (b : Bool) : NormedSpace 𝕜 (Space b 𝕜 Z X) := ⟨fun a x => ((c b).norm_smul a x).le⟩
      let E := fun b => Completion (Space b 𝕜 Z X)
      let i : ∀ b, Space b 𝕜 Z X →ₗᵢ[𝕜] E b := fun _ => Completion.toComplₗᵢ
      ∃ P : E true →L[𝕜] E false, ‖P‖ ≤ 1 ∧
        (∀ t : Z ⊗[𝕜] X, P (i true t) = i false t) ∧ Function.Injective P

end JointAnalysis.AN08.ApproxInjectivitySpec

import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_01

open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.C06_04Spec
open AN07.TensorTopologySpec C06_01Spec

open Filter Topology

def representations : Prop :=
  ∀ (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y] [CompleteSpace X] [CompleteSpace Y],
    letI : Norm (Space true 𝕜 X Y) :=
      ⟨value true 𝕜 X Y (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y)⟩
    ∀ (c : NormedSpace.Core 𝕜 (Space true 𝕜 X Y))
      (h : topology true 𝕜 X Y =
        (PseudoEMetricSpace.ofSeminormedSpaceCore c.toCore).toUniformSpace.toTopologicalSpace),
      letI := NormedAddCommGroup.ofCoreReplaceTopology c h
      letI : NormedSpace 𝕜 (Space true 𝕜 X Y) := ⟨fun a x => (c.norm_smul a x).le⟩
      let j : Space true 𝕜 X Y →ₗᵢ[𝕜] completedValue true 𝕜 X Y := Completion.toComplₗᵢ
      ∀ (u : completedValue true 𝕜 X Y),
        IsGLB {r : ℝ | ∃ (x : ℕ → X) (y : ℕ → Y),
          HasSum (fun i => j (x i ⊗ₜ[𝕜] y i)) u ∧
          Summable (fun i => ‖x i‖ * ‖y i‖) ∧
          (∑' i, ‖x i‖ * ‖y i‖) = r} ‖u‖ ∧
        ∃ (x : ℕ → X) (y : ℕ → Y),
          HasSum (fun i => j (x i ⊗ₜ[𝕜] y i)) u ∧
          Summable (fun i => ‖x i‖ * ‖y i‖) ∧
          Summable (fun i => ‖x i‖) ∧ Tendsto y atTop (𝓝 0)

end JointAnalysis.AN08.C06_04Spec

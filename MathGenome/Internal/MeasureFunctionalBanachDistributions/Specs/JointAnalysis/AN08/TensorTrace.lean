import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PiLinearize

open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.TensorTraceSpec
open AN07.TensorTopologySpec

/-- Evaluation determines a unique continuous functional on the completed
projective tensor product, and this functional is contractive. -/
def traceLinearization : Prop :=
  ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X],
    let D := X →L[𝕜] 𝕜
    letI : Norm (Space true 𝕜 D X) :=
      ⟨value true 𝕜 D X (normSeminorm 𝕜 D) (normSeminorm 𝕜 X)⟩
    ∃ (c : NormedSpace.Core 𝕜 (Space true 𝕜 D X))
      (h : topology true 𝕜 D X =
        (PseudoEMetricSpace.ofSeminormedSpaceCore c.toCore).toUniformSpace.toTopologicalSpace),
      letI := NormedAddCommGroup.ofCoreReplaceTopology c h
      letI : NormedSpace 𝕜 (Space true 𝕜 D X) := ⟨fun a x => (c.norm_smul a x).le⟩
      let j : Space true 𝕜 D X →ₗᵢ[𝕜] C06_01Spec.completedValue true 𝕜 D X :=
        Completion.toComplₗᵢ
      ∃ tr : C06_01Spec.completedValue true 𝕜 D X →L[𝕜] 𝕜,
        ‖tr‖ ≤ 1 ∧ (∀ (f : X →L[𝕜] 𝕜) x, tr (j (f ⊗ₜ[𝕜] x)) = f x) ∧
        ∀ S : C06_01Spec.completedValue true 𝕜 D X →L[𝕜] 𝕜,
          (∀ (f : X →L[𝕜] 𝕜) x, S (j (f ⊗ₜ[𝕜] x)) = f x) → S = tr

end JointAnalysis.AN08.TensorTraceSpec

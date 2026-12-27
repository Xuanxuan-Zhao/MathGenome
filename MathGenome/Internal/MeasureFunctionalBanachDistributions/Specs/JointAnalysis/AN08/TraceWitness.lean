import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.TensorTrace

open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.TraceWitnessSpec
open AN07.TensorTopologySpec

/-- Failure of AP gives a trace-one tensor in the kernel of the canonical
operator map. Both continuous maps are specified on the dense tensor span. -/
def witness : Prop :=
  ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X], ¬ Specs.HasApproximationProperty 𝕜 X →
    let D := X →L[𝕜] 𝕜
    letI : Norm (Space true 𝕜 D X) :=
      ⟨value true 𝕜 D X (normSeminorm 𝕜 D) (normSeminorm 𝕜 X)⟩
    ∃ (c : NormedSpace.Core 𝕜 (Space true 𝕜 D X))
      (h : topology true 𝕜 D X =
        (PseudoEMetricSpace.ofSeminormedSpaceCore c.toCore).toUniformSpace.toTopologicalSpace),
      letI := NormedAddCommGroup.ofCoreReplaceTopology c h
      letI : NormedSpace 𝕜 (Space true 𝕜 D X) := ⟨fun a x => (c.norm_smul a x).le⟩
      let E := Completion (Space true 𝕜 D X)
      let i : Space true 𝕜 D X →ₗᵢ[𝕜] E := Completion.toComplₗᵢ
      ∃ (J : E →L[𝕜] Specs.approximable 𝕜 X X) (tr : E →L[𝕜] 𝕜),
        (∀ t : D ⊗[𝕜] X, (J (i t)).val = FiniteRankTensorSpec.mapValue 𝕜 X X t) ∧
        (∀ (f : D) x, tr (i (f ⊗ₜ[𝕜] x)) = f x) ∧
        ∃ u : E, J u = 0 ∧ tr u = 1

end JointAnalysis.AN08.TraceWitnessSpec

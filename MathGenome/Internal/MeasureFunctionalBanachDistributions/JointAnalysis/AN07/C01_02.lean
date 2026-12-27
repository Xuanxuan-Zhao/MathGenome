import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_02
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C02Completion

namespace JointAnalysis.AN07.C01_02

theorem subspaces : Spec.Subspaces := by
  intro 𝕜 E _ _ _ M
  constructor
  · intro hM
    exact (completeSpace_coe_iff_isComplete.mp hM).isClosed
  · intro hE hM
    exact hM.isComplete.completeSpace_coe

theorem completion_embedding : Spec.CompletionEmbedding := by
  intro 𝕜 E _ _ _
  let i : E →ₗᵢ[𝕜] UniformSpace.Completion E := UniformSpace.Completion.toComplₗᵢ
  exact ⟨inferInstance, UniformSpace.Completion.denseRange_coe, i.isometry, i.injective⟩

theorem extension : Spec.Extension := by
  intro 𝕜 E H F _ _ _ _ _ _ _ _ i hi T
  exact ExpandedFA.P1.C02Completion.completion_extension 𝕜 E H i hi F T

theorem completion_uniqueness : Spec.CompletionUniqueness :=
  ExpandedFA.P1.C02Completion.completion_uniqueness

end JointAnalysis.AN07.C01_02

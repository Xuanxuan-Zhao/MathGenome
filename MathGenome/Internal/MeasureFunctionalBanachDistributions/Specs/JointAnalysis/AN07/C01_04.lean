import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_03

namespace JointAnalysis.AN07.C01_04.Spec

open UniformSpace

universe u v

def CompletingQuotient : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M : Submodule 𝕜 E) [IsClosed (M : Set E)],
    let i : E →ₗᵢ[𝕜] Completion E := Completion.toComplₗᵢ
    let N := (M.map i.toLinearMap).topologicalClosure
    ∃! U : Completion (E ⧸ M) ≃ₗᵢ[𝕜] (Completion E ⧸ N),
      ∀ x : E, U (M.mkQ x : Completion (E ⧸ M)) = N.mkQ (i x)

end JointAnalysis.AN07.C01_04.Spec

import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS

open ExpandedFA.P1

namespace JointAnalysis.AN07.CompactDiskEvaluationSpec

def Evaluation : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E], LCS 𝕜 E →
    ∀ D : Set E, D.Nonempty → IsCompact D → AbsolutelyConvex 𝕜 D →
    ∀ Φ : (E →L[𝕜] 𝕜) →ₗ[𝕜] 𝕜,
      (∀ ℓ, ‖Φ ℓ‖ ≤ sSup ((fun x => ‖ℓ x‖) '' D)) →
      ∃ x ∈ D, ∀ ℓ, Φ ℓ = ℓ x

end JointAnalysis.AN07.CompactDiskEvaluationSpec

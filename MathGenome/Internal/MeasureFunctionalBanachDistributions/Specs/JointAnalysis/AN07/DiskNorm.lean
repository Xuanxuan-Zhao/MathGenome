import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS

open ExpandedFA.P1

namespace JointAnalysis.AN07.DiskNormSpec

/-- The norm topology on the span is specified explicitly to distinguish it
from the ambient subspace topology. -/
def CompactDisk : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    LCS 𝕜 E → ∀ D : Set E, D.Nonempty → IsCompact D → AbsolutelyConvex 𝕜 D →
    let S := Submodule.span 𝕜 D
    letI : Norm S := ⟨fun x => gauge D (x : E)⟩
    Absorbing (Subtype.val ⁻¹' D : Set S) ∧
    (∀ x : S, gauge D (x : E) ≤ 1 ↔ (x : E) ∈ D) ∧
    (∀ q : Seminorm 𝕜 E, Continuous q → ∀ x : S,
      q (x : E) ≤ gauge D (x : E) * sSup (q '' D)) ∧
    ∃ c : NormedSpace.Core 𝕜 S,
      letI : NormedAddCommGroup S := NormedAddCommGroup.ofCore c
      @Continuous S E (inferInstance : MetricSpace S).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ S.subtype

end JointAnalysis.AN07.DiskNormSpec

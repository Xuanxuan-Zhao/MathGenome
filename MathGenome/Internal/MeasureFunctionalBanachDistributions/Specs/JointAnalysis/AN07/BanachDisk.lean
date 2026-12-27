import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.DiskNorm

open ExpandedFA.P1

namespace JointAnalysis.AN07.BanachDiskSpec

/-- Completeness and continuity use the gauge metric on the span. -/
def BanachDisk : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    LCS 𝕜 E → ∀ D : Set E, D.Nonempty → IsCompact D → AbsolutelyConvex 𝕜 D →
    let S := Submodule.span 𝕜 D
    letI : Norm S := ⟨fun x => gauge D (x : E)⟩
    (∀ x : S, gauge D (x : E) ≤ 1 ↔ (x : E) ∈ D) ∧
    ∃ c : NormedSpace.Core 𝕜 S,
      letI : NormedAddCommGroup S := NormedAddCommGroup.ofCore c
      let U := (inferInstance : MetricSpace S).toPseudoMetricSpace.toUniformSpace
      @Continuous S E U.toTopologicalSpace _ S.subtype ∧ @CompleteSpace S U

end JointAnalysis.AN07.BanachDiskSpec

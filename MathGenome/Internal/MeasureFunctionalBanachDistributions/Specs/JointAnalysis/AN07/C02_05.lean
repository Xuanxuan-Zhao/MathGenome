import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS

open scoped Topology

namespace JointAnalysis.AN07.C02_05Spec

/-- AN07-C02-05. A norm is a definite seminorm (AN07-C01-01).
Its singleton family must generate the given topology. -/
def Normability : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    ExpandedFA.P1.LCS 𝕜 E →
    ((∃ p : Seminorm 𝕜 E, (∀ x, p x = 0 ↔ x = 0) ∧
      WithSeminorms (fun _ : Unit => p)) ↔
      ∃ U ∈ 𝓝 (0 : E), ExpandedFA.P1.Bounded U)

end JointAnalysis.AN07.C02_05Spec

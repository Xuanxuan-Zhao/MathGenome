import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_01

open ExpandedFA.P1 TopologicalSpace

namespace JointAnalysis.AN07.MetrizableBornologicalSpec

/-- AN07-D01-03, last sentence. -/
def statement : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E] [MetrizableSpace E],
    LCS 𝕜 E → IsBornological 𝕜 E

end JointAnalysis.AN07.MetrizableBornologicalSpec

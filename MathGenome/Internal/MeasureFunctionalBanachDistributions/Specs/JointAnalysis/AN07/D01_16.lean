import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_10
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_01

namespace JointAnalysis.AN07.D01_16.Spec
open ExpandedFA.P1

def CompactClosure : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E],
    TranslationComplete E → D01_10.Spec.NuclearSpaceValue 𝕜 E →
    ∀ S : Set E, Bounded S → IsCompact (closure S)

def FrechetMontel : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E],
    FrechetSpace 𝕜 E → D01_10.Spec.NuclearSpaceValue 𝕜 E → IsMontel 𝕜 E

end JointAnalysis.AN07.D01_16.Spec

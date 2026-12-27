import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BanachDisk
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_01

open ExpandedFA.P1

namespace JointAnalysis.AN07.D01_07Spec

def compactDisk.{u,v} : Prop := BanachDiskSpec.BanachDisk.{u,v}

def barrelBornivorous : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    LCS 𝕜 E → IsSemiMontel E → ∀ A : Set E, IsBarrel 𝕜 A → IsBornivorous 𝕜 A

def barrelledIff : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    LCS 𝕜 E → IsSemiMontel E → (IsBarrelled 𝕜 E ↔ IsInfrabarrelled 𝕜 E)

end JointAnalysis.AN07.D01_07Spec

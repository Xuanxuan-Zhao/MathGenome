import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_11
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.HSLink

open scoped lp
namespace JointAnalysis.AN07.D01_13.Spec
open TensorTopologySpec

universe w u v

def AllLCS (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop :=
  ∀ (F : Type w) [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]
    [LocallyConvexSpace ℝ F] [T2Space F],
    topology true 𝕜 E F = topology false 𝕜 E F

def AllBanach (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] : Prop :=
  ∀ (F : Type w) [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
    topology true 𝕜 E F = topology false 𝕜 E F

/-- Include the universe of the scalar field for the actual ℓ¹ test space,
as well as an independently arbitrary universe of test spaces. -/
def Test : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E] [T2Space E],
    let N := D01_10.Spec.NuclearSpaceValue 𝕜 E
    (N ↔ (AllLCS.{u,u,v} 𝕜 E ∧ AllLCS.{w,u,v} 𝕜 E)) ∧
    (N ↔ (AllBanach.{u,u,v} 𝕜 E ∧ AllBanach.{w,u,v} 𝕜 E)) ∧
    (N ↔ topology true 𝕜 E ℓ¹(ℕ, 𝕜) = topology false 𝕜 E ℓ¹(ℕ, 𝕜))

end JointAnalysis.AN07.D01_13.Spec

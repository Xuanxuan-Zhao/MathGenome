import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.MetrizableBornological

open ExpandedFA.P1

namespace JointAnalysis.AN07.D01_03Spec

universe u v w

def MapTest (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [Module ℝ E] [TopologicalSpace E] : Prop :=
  ∀ (F : Type w) [AddCommGroup F] [Module 𝕜 F] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F] [T2Space F],
    LCS 𝕜 F → ∀ T : E →ₗ[𝕜] F, (∀ B : Set E, Bounded B → Bounded (T '' B)) → Continuous T

def forward : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    LCS 𝕜 E → IsBornological 𝕜 E → MapTest.{u,v,w} 𝕜 E

def characterization : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    LCS 𝕜 E → (IsBornological 𝕜 E ↔ MapTest.{u,v,v} 𝕜 E)

def metrizable : Prop := MetrizableBornologicalSpec.statement.{u,v}

end JointAnalysis.AN07.D01_03Spec

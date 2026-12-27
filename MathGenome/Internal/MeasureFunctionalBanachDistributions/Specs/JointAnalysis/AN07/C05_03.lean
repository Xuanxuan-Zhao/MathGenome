import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS

open ExpandedFA.P1

namespace JointAnalysis.AN07.C05_03Spec

/-- The three conclusions of AN07-C05-03 for the given pair of spaces. -/
def Assertions (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] : Prop :=
  ∀ T : E →ₗ[𝕜] F,
    (Continuous T → Function.Surjective T → IsOpenMap T) ∧
    (Continuous T → ∀ h : Function.Bijective T,
      Continuous (LinearEquiv.ofBijective T h).symm) ∧
    (Continuous T ↔ IsClosed {p : E × F | p.2 = T p.1})

def General : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F],
    FSpace 𝕜 E → FSpace 𝕜 F → Assertions 𝕜 E F

def Frechet : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [Module ℝ F] [IsScalarTower ℝ 𝕜 F] [TopologicalSpace F],
    FrechetSpace 𝕜 E → FrechetSpace 𝕜 F → Assertions 𝕜 E F

def Banach : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F],
    Assertions 𝕜 E F

end JointAnalysis.AN07.C05_03Spec

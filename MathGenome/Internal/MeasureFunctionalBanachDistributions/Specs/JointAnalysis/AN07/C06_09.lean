import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Mackey
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D01_01

namespace JointAnalysis.AN07.C06_09Spec
open ExpandedFA.P1 C12DualPairSpec

def Compatible {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜) (t : TopologicalSpace E) : Prop :=
  letI := Module.restrictScalars ℝ 𝕜 E
  letI := IsScalarTower.restrictScalars ℝ 𝕜 E
  letI := t
  T2Space E ∧ LCS 𝕜 E ∧ ∀ g : E →ₗ[𝕜] 𝕜, Continuous g ↔ ∃ y, B y = g

/-- Lean orders topologies with the finest first. -/
def Extremes : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [AddCommGroup F] [Module 𝕜 F] (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜),
    B.SeparatingLeft → B.SeparatingRight →
    IsLeast {t | Compatible B t} (Mackey.Spec.tauValue B) ∧
    IsGreatest {t | Compatible B t} (DualPairTopologyValue 𝕜 E F B)

def Barrelled : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [t : TopologicalSpace E] [T2Space E],
    LCS 𝕜 E → IsBarrelled 𝕜 E → t = Mackey.Spec.tauValue (topDualPairing 𝕜 E)

end JointAnalysis.AN07.C06_09Spec

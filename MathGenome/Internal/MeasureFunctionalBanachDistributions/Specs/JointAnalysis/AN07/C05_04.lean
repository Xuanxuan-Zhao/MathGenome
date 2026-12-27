import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C05_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_03
import Mathlib.LinearAlgebra.Isomorphisms

open ExpandedFA.P1

namespace JointAnalysis.AN07.C05_04.Spec

def QuotientHomeomorphism : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F],
    FSpace 𝕜 E → FSpace 𝕜 F → ∀ T : E →ₗ[𝕜] F, Continuous T →
    ∀ h : Function.Surjective T,
      Continuous (T.quotKerEquivOfSurjective h) ∧
      Continuous (T.quotKerEquivOfSurjective h).symm

def QuotientEstimate : Prop :=
  ∀ (𝕜 E F : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (T : E →ₗ[𝕜] F), Continuous T → Function.Surjective T →
    ∃ C : ℝ, 0 < C ∧ ∀ x : E,
      sInf ((fun z : E => ‖x + z‖) '' (LinearMap.ker T : Set E)) ≤ C * ‖T x‖

end JointAnalysis.AN07.C05_04.Spec

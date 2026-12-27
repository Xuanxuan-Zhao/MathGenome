import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS
import Mathlib.Analysis.Normed.Operator.Basic

namespace JointAnalysis.AN07.C04_01Spec

def RealExtension : Prop :=
  ∀ {E : Type*} [AddCommGroup E] [Module ℝ E] (M : Submodule ℝ E) (p : E → ℝ),
    (∀ x y, p (x + y) ≤ p x + p y) →
    (∀ t : ℝ, 0 < t → ∀ x, p (t • x) = t * p x) →
    ∀ f : M →ₗ[ℝ] ℝ, (∀ m : M, f m ≤ p m) →
      ∃ F : E →ₗ[ℝ] ℝ, (∀ m : M, F m = f m) ∧ ∀ x, F x ≤ p x

def SeminormExtension : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (p : Seminorm 𝕜 E) (M : Submodule 𝕜 E) (f : M →ₗ[𝕜] 𝕜),
    (∀ m : M, ‖f m‖ ≤ p m) →
      ∃ F : E →ₗ[𝕜] 𝕜, (∀ m : M, F m = f m) ∧ ∀ x, ‖F x‖ ≤ p x

def NormExtension : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (M : Submodule 𝕜 E) (f : M →L[𝕜] 𝕜),
    ∃ F : E →L[𝕜] 𝕜, (∀ m : M, F m = f m) ∧ ‖F‖ = ‖f‖

def ContinuousExtension : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    ExpandedFA.P1.LCS 𝕜 E → ∀ (M : Submodule 𝕜 E) (f : M →L[𝕜] 𝕜),
      ∃ F : E →L[𝕜] 𝕜, ∀ m : M, F m = f m

def SeparatesPoints : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    ExpandedFA.P1.LCS 𝕜 E → ∀ x y : E, x ≠ y → ∃ f : E →L[𝕜] 𝕜, f x ≠ f y

def NormingTest : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] (p : Seminorm 𝕜 E),
    Continuous p → ∀ x : E, ∃ f : E →L[𝕜] 𝕜,
      f x = (p x : 𝕜) ∧ ∀ y, ‖f y‖ ≤ p y

end JointAnalysis.AN07.C04_01Spec

import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Operator.NNNorm

namespace JointAnalysis.AN07.C01_01.Spec

universe u v w

def BoundedType :=
  ∀ (𝕜 : Type u) (E : Type v) (F : Type w) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F],
    (E →ₗ[𝕜] F) → Prop

def BoundedValue : BoundedType :=
  fun _ _ _ _ _ _ _ _ T => ∃ C : ℝ, ∀ x, ‖T x‖ ≤ C * ‖x‖

def NormLaws : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (x y : E) (a : 𝕜),
    0 ≤ ‖x‖ ∧ ‖x + y‖ ≤ ‖x‖ + ‖y‖ ∧ ‖a • x‖ = ‖a‖ * ‖x‖ ∧
    (‖x‖ = 0 ↔ x = 0) ∧ dist x y = ‖x - y‖

def BanachCriterion : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    CompleteSpace E ↔ IsComplete (Set.univ : Set E)

def BoundedCriterion : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) (F : Type w) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (T : E →ₗ[𝕜] F),
    ((∃ C : ℝ, ∀ x, ‖T x‖ ≤ C * ‖x‖) ↔ Continuous T) ∧
    (ContinuousAt T 0 ↔ Continuous T) ∧
    (Continuous T ↔ ∃ S : E →L[𝕜] F, S.toLinearMap = T)

def OperatorNorm : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) (F : Type w) [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (T : E →L[𝕜] F),
    LipschitzWith ‖T‖₊ T ∧ ‖T‖ = sSup ((fun x => ‖T x‖) '' {x : E | ‖x‖ ≤ 1})

end JointAnalysis.AN07.C01_01.Spec

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Real.Sqrt

noncomputable section
open scoped BoundedContinuousFunction
namespace JointAnalysis.AN07.D01_12Spec

/-- The dual unit ball with the discrete topology so all bounded functions qualify. -/
structure Test (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] where
  φ : X →L[𝕜] 𝕜
  bound : ‖φ‖ ≤ 1

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

instance : TopologicalSpace (Test 𝕜 X) := ⊥
instance : DiscreteTopology (Test 𝕜 X) := ⟨rfl⟩
instance : Nonempty (Test 𝕜 X) := ⟨0, by simp⟩

theorem test_le (d : Test 𝕜 X) (x : X) : ‖d.φ x‖ ≤ ‖x‖ :=
  (d.φ.le_opNorm x).trans ((mul_le_mul_of_nonneg_right d.bound (norm_nonneg x)).trans_eq
    (one_mul _))

def evaluation (𝕜 : Type*) [RCLike 𝕜] [NormedSpace 𝕜 X] (x : X) : Test 𝕜 X →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun d => ‖d.φ x‖) ‖x‖
    (fun d => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact test_le d x)

def Domination : Prop :=
  ∀ (K E F : Type*) [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F] (T : E →L[K] F) (C : ℝ), 0 < C →
    (∀ (n : ℕ) (x : Fin n → E), ∑ i, ‖T (x i)‖ ≤
      C * ⨆ d : Test K E, ∑ i, ‖d.φ (x i)‖) →
    ∃ P : (Test K E →ᵇ ℝ) →L[ℝ] ℝ, (∀ f, (∀ d, 0 ≤ f d) → 0 ≤ P f) ∧ P 1 = 1 ∧
      ∀ x : E, ‖T x‖ ≤ C * P (evaluation K x) ∧
        C * P (evaluation K x) ≤ C * Real.sqrt (P (evaluation K x ^ 2)) ∧
        C * Real.sqrt (P (evaluation K x ^ 2)) ≤ C * ‖x‖

end JointAnalysis.AN07.D01_12Spec

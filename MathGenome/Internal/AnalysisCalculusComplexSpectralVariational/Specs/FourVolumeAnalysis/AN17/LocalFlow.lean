import Mathlib.Analysis.ODE.ExistUnique

open Set Metric
open scoped NNReal

namespace Specs.FourVolumeAnalysis.AN17

def localFlow : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (W : X → X), LocallyLipschitz W → (∀ x, ‖W x‖ ≤ 1) →
    ∀ x₀ : X, ∃ r T : ℝ, 0 < r ∧ 0 < T ∧ ∃ F : X → ℝ → X,
      (∀ x ∈ closedBall x₀ r, F x 0 = x ∧
        ∀ t ∈ Ioo (-T) T, HasDerivAt (F x) (-W (F x t)) t) ∧
      ContinuousOn (Function.uncurry F) (closedBall x₀ r ×ˢ Ioo (-T) T) ∧
      ∃ C : ℝ≥0, ∀ t ∈ Ioo (-T) T, LipschitzOnWith C (F · t) (closedBall x₀ r)

def flowUnique : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (W : X → X), LocallyLipschitz W →
    ∀ {s : Set ℝ}, OrdConnected s → ∀ {f g : ℝ → X} {a : ℝ}, a ∈ s →
      (∀ t ∈ s, HasDerivAt f (-W (f t)) t) →
      (∀ t ∈ s, HasDerivAt g (-W (g t)) t) →
      f a = g a → EqOn f g s

end Specs.FourVolumeAnalysis.AN17

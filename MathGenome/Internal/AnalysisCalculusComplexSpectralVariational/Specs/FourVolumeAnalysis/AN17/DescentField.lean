import Mathlib.Analysis.Calculus.ContDiff.Basic

universe u

def Specs.AN17.descentField : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (J : X → ℝ) (_ : ContDiff ℝ 1 J)
    (c δ σ : ℝ) (_ : 0 < δ) (_ : 0 < σ)
    (_ : ∀ x, |J x - c| ≤ 2 * δ → σ ≤ ‖fderiv ℝ J x‖),
    ∃ W : X → X, LocallyLipschitz W ∧ ∀ x,
      ‖W x‖ ≤ 1 ∧ (3 * δ / 2 ≤ |J x - c| → W x = 0) ∧
      0 ≤ fderiv ℝ J x (W x) ∧ (|J x - c| ≤ δ → σ / 2 ≤ fderiv ℝ J x (W x))

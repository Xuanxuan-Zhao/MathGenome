import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set

def Specs.FourVolumeAnalysis.AN17.quantitativeDeformation : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] (J : X → ℝ) (_ : ContDiff ℝ 1 J)
    (c δ σ : ℝ) (_ : 0 < δ) (_ : 0 < σ)
    (_ : ∀ x, |J x - c| ≤ 2 * δ → σ ≤ ‖fderiv ℝ J x‖),
    ∃ η : ℝ × X → X, ContinuousOn η (Icc 0 (2 * δ / σ) ×ˢ univ) ∧
      (∀ x, η (0, x) = x) ∧
      (∀ t ∈ Icc 0 (2 * δ / σ), ∀ x,
        (3 * δ / 2 ≤ |J x - c| → η (t, x) = x) ∧
        ‖η (t, x) - x‖ ≤ t ∧ J (η (t, x)) ≤ J x) ∧
      ∀ x, J x ≤ c + δ / 2 → J (η (2 * δ / σ, x)) ≤ c - δ / 2

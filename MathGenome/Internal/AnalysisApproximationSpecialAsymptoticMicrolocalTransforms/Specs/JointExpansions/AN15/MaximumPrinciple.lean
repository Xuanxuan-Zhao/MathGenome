import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set

namespace JointExpansions.AN15

/-- The scalar operator of Lemma 5.1, with one-sided derivatives at the endpoints. -/
noncomputable def scalarOp (η : ℝ) (a b u : ℝ → ℝ) (x : ℝ) : ℝ :=
  η * derivWithin (derivWithin u (Icc 0 1)) (Icc 0 1) x +
    a x * derivWithin u (Icc 0 1) x + b x * u x

def MaximumPrincipleSpec : Prop :=
  ∀ (η : ℝ) (a b ψ : ℝ → ℝ), 0 < η →
    ContinuousOn a (Icc 0 1) → ContinuousOn b (Icc 0 1) →
    (∀ x ∈ Icc (0 : ℝ) 1, b x ≤ 0) →
    ContDiffOn ℝ 2 ψ (Icc 0 1) →
    (∀ x ∈ Icc (0 : ℝ) 1, 0 < ψ x) →
    (∀ x ∈ Icc (0 : ℝ) 1, scalarOp η a b ψ x < 0) →
    ∀ u : ℝ → ℝ, ContDiffOn ℝ 2 u (Icc 0 1) →
    (∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ scalarOp η a b u x) →
    u 0 ≤ 0 → u 1 ≤ 0 → ∀ x ∈ Icc (0 : ℝ) 1, u x ≤ 0

end JointExpansions.AN15

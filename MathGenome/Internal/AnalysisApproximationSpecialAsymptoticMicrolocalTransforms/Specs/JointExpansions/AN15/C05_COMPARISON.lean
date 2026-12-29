import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.MaximumPrinciple

namespace JointExpansions.AN15
open Set
local notation "J" => Icc (0 : ℝ) 1

/-- Lemma 5.1. Uniqueness concerns restrictions to the closed interval. -/
def ScalarComparisonSpec : Prop :=
  MaximumPrincipleSpec ∧
  ∀ (η : ℝ) (a b ψ : ℝ → ℝ), 0 < η →
    ContinuousOn a J → ContinuousOn b J → (∀ x ∈ J, b x ≤ 0) →
    ContDiffOn ℝ 2 ψ J → (∀ x ∈ J, 0 < ψ x) →
    (∀ x ∈ J, scalarOp η a b ψ x < 0) →
    (∀ f : ℝ → ℝ, ContinuousOn f J → ∀ α β : ℝ,
      ∃ y : ℝ → ℝ, ContDiffOn ℝ 2 y J ∧ EqOn (scalarOp η a b y) f J ∧
        y 0 = α ∧ y 1 = β ∧
        ∀ z : ℝ → ℝ, ContDiffOn ℝ 2 z J → EqOn (scalarOp η a b z) f J →
          z 0 = α → z 1 = β → EqOn z y J) ∧
    (∀ f y v w : ℝ → ℝ, ContDiffOn ℝ 2 y J → EqOn (scalarOp η a b y) f J →
      ContDiffOn ℝ 2 v J → ContDiffOn ℝ 2 w J → (∀ x ∈ J, 0 ≤ w x) →
      (∀ x ∈ J, |scalarOp η a b v x - f x| ≤ -scalarOp η a b w x) →
      |v 0 - y 0| ≤ w 0 → |v 1 - y 1| ≤ w 1 →
      ∀ x ∈ J, |v x - y x| ≤ w x)

end JointExpansions.AN15

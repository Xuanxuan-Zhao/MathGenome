import Mathlib.Analysis.Calculus.ContDiff.Basic

open Set
open scoped ContDiff
namespace JointTopology.Contracts

/-- TOP02-4.5. U is the domain of the identity and V is a common
two-sided open domain for both smooth coefficients. -/
def evenOddDivisionType : Prop :=
  ∀ (a b : ℝ) (W : Set (ℝ × ℝ)), IsOpen W → Icc a b ×ˢ {0} ⊆ W →
  ∀ h : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ h W →
  ∃ (U V : Set (ℝ × ℝ)) (A B : ℝ × ℝ → ℝ),
    IsOpen U ∧ Icc a b ×ˢ {0} ⊆ U ∧ U ⊆ W ∧
    IsOpen V ∧ Icc a b ×ˢ {0} ⊆ V ∧
    ContDiffOn ℝ ∞ A V ∧ ContDiffOn ℝ ∞ B V ∧
    ∀ p ∈ U, (p.1, p.2 ^ 2) ∈ V ∧
      h p = A (p.1, p.2 ^ 2) + p.2 * B (p.1, p.2 ^ 2)

end JointTopology.Contracts

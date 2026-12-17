import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TailCriteria

open scoped Topology

namespace ArithmeticShiftLaws.AbsoluteTruncationSpec

open CoreSpec TailCriteriaSpec

/-- The absolute divisor tail has a uniform probability bound over positive cutoffs. -/
def absolute_divisor_tail_uniformStatement : Prop :=
  ∀ (J : ℕ → ℂ), IsMultiplicative J → PrimeTailCriterion J →
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ N : ℕ, 0 < N →
        prefixEventProbability N {n | ε < absoluteDivisorTail J D n} < δ

/-- Condition (i) implies condition (ii) of the sharp truncation theorem. -/
def absolute_tail_negligibleStatement : Prop :=
  ∀ (J : ℕ → ℂ), IsMultiplicative J → PrimeTailCriterion J →
    AbsoluteTailNegligible id J

/-- One event controls every input bounded by one on positive integers. -/
def signed_divisor_tail_uniformStatement : Prop :=
  ∀ (J : ℕ → ℂ), IsMultiplicative J → PrimeTailCriterion J →
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ N : ℕ, 0 < N →
        prefixEventProbability N
          {n | ∃ f : ℕ → ℂ, (∀ m : ℕ, 0 < m → ‖f m‖ ≤ 1) ∧
            ε < ‖truncationError J f D n‖} < δ

end ArithmeticShiftLaws.AbsoluteTruncationSpec

import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs

open scoped BigOperators

namespace Specs.OrdinaryV89.NegativeSeries

/-- The squared-character Dirichlet series at real part (1+1/\log X).
The natural-number series is the sum over positive integers extended by zero. -/
def seriesLowerBound : Prop :=
  ∀ K : ℝ, ∃ c : ℝ, 0 < c ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (X t : ℝ),
      Real.exp 1 ≤ X →
      (∑ p ∈ LocalUniformity.primesUpTo X,
        (1 + (_root_.OrdinaryV89.characterTwist χ t p).re) / (p : ℝ)) ≤ K →
      c * Real.log X ≤
        ‖∑' n : ℕ, (if n = 0 then 0 else
          (_root_.OrdinaryV89.characterTwist χ t n) ^ 2 *
            (((n : ℝ) ^ (-1 - (Real.log X)⁻¹) : ℝ) : ℂ))‖

end Specs.OrdinaryV89.NegativeSeries

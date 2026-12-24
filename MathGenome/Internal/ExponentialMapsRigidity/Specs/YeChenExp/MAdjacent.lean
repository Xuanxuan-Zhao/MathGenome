import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

namespace Specs.YeChenExp.MAdjacent

/-- The closest singular return modulus drops by at most a uniform factor at
each time (n \ge 2), under the standing recurrent hypotheses. -/
def adjacent_return_bound_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ), MRegime.MRegime c μ →
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (Exp.b c (n - 1)).toReal ≤ C * (Exp.b c n).toReal

end Specs.YeChenExp.MAdjacent

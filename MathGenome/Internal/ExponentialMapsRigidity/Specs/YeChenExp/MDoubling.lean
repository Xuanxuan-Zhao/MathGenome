import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Specs.YeChenExp.MDoubling

/-- The comparison of closest return moduli at times (N) and (2N), and
their polynomial lower bound, from Proposition 14.1. -/
def closest_return_doubling_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ), MRegime.MRegime c μ →
    ∃ C κ β : ℝ, 0 < C ∧ 0 < κ ∧ 0 < β ∧
      ∀ N : ℕ, 1 ≤ N →
        (Exp.b c (2 * N)).toReal ≤ (Exp.b c N).toReal ∧
        (Exp.b c N).toReal ≤ C * (Exp.b c (2 * N)).toReal ∧
        κ * (N : ℝ) ^ (-β) ≤ (Exp.b c N).toReal

end Specs.YeChenExp.MDoubling

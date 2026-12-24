import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

open Function

namespace Specs.YeChenExp.MAvoid

/-- The disk avoidance estimate in Proposition 14.1, expressed by the
maximum of the moduli at the two ends of each orbit segment. -/
def disk_avoidance_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ), MRegime.MRegime c μ →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (N j : ℕ), 1 ≤ j → j ≤ N → ∀ z : ℂ,
        δ * (Exp.b c N).toReal ≤ max ‖z‖ ‖(Exp.f c)^[j] z‖

end Specs.YeChenExp.MAvoid

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MInverseRadius

open scoped ENNReal

namespace Specs.YeChenExp.MLastRadius

/-- The first return scale at level (s) and the estimates for the
last inverse disk at each visit of modulus at most twice that scale. -/
def last_inverse_radius_bounds_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    ∃ ε L C : ℝ, 0 < ε ∧ 0 < L ∧ 0 < C ∧
      ∀ s : ℝ, 0 < s → s < ε →
        ∃ p₀ : ℕ, 1 ≤ p₀ ∧ (∀ n < p₀, ENNReal.ofReal s < Exp.b c n) ∧
          let r := (Exp.b c p₀).toReal
          r = ‖Exp.a c p₀‖ ∧ L * s ≤ r ∧ r ≤ s ∧
          ∀ p : ℕ, 1 ≤ p → p ≤ p₀ → ‖Exp.a c p‖ ≤ 2 * r →
            r ≤ (Exp.b c p).toReal ∧ (Exp.b c p).toReal ≤ ‖Exp.a c p‖ ∧
            ‖Exp.D c p‖ ≤ C ∧
            let δ := MInverseRadius.inverseRadius c (p - 1) 0
            ENNReal.ofReal (L * ‖Exp.D c p‖) ≤ δ ∧
            min δ 1 ≤ ENNReal.ofReal (C * ‖Exp.D c p‖)

end Specs.YeChenExp.MLastRadius

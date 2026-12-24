import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MGaps

open Filter MeasureTheory

namespace Specs.YeChenExp.M135

/-- Proposition 13.5. The positive-time logarithmic record gaps are bounded
above at almost every nonzero point where the invariant line field has unit modulus. -/
def record_gaps_bounded_ae_type : Prop :=
  ∀ (c : Exp.Parameter) (μ : ℂ → ℂ), ¬ Exp.Hyperbolic c →
    Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ →
    ∀ᵐ x ∂Base.planeArea, x ≠ 0 → ‖μ x‖ = 1 →
      ∃ C : ℝ, ∀ n : ℕ, 0 < n → MGaps.recordGap c n x ≤ C

end Specs.YeChenExp.M135

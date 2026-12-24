import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MHorizontal
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

open Filter
open scoped Topology

namespace Specs.YeChenExp.MHorizontalLimit

/-- The pointwise limits in the horizontal stretching lemma, for a fixed
marked unit Lebesgue point and an ordinary sequence of horizontal charts. -/
def horizontal_chart_limit_type : Prop :=
  ∀ (c x : ℂ) (μ : ℂ → ℂ), ∀ hc : c ≠ 0, x ∈ Julia.J c →
    Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ →
    Field.IsLebesguePoint μ x → ‖μ x‖ = 1 →
    ∀ (A : ℕ → MHorizontal.HorizontalChart ⟨c, hc⟩ x),
      Tendsto (fun n => (A n).h) atTop atBot →
      Tendsto (fun n => (A n).B) atTop atTop →
      Tendsto (fun n => (A n).S) atTop (𝓝 ⊤) →
      ∀ (N : ℝ), 1 < N →
        Tendsto (fun n => (A n).P (-(N : ℂ))) atTop (𝓝 x) ∧
        Tendsto (fun n => deriv (A n).P (-(N : ℂ)) / deriv (A n).P (-1))
          atTop (𝓝 1)

end Specs.YeChenExp.MHorizontalLimit

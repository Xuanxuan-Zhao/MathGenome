import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

open MeasureTheory

namespace Specs.YeChenExp.ContinuousField

/-- An invariant Julia line field of an exponential map has no continuous
unit-modulus representative on a nonempty open disk. -/
def no_continuous_line_field_on_disk_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 → ∀ (μ : ℂ → ℂ),
    Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ →
    ∀ (w : ℂ) (r : ℝ), 0 < r →
    ¬ ∃ ν : ℂ → ℂ, ContinuousOn ν (Base.disk w r) ∧
      (∀ z ∈ Base.disk w r, ‖ν z‖ = 1) ∧
      ν =ᵐ[Base.planeArea.restrict (Base.disk w r)] μ

end Specs.YeChenExp.ContinuousField

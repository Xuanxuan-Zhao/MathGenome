import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.NoAttraction

namespace Specs.YeChenExp.Deformation

/-- A parameter whose Julia set supports an invariant line field has an open
neighborhood in the exponential parameter space free of attracting cycles. -/
def deforming_invariant_line_field_type : Prop :=
  ∀ (c : Exp.Parameter) (μ : ℂ → ℂ),
    Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ →
    ∃ U : Set Exp.Parameter, IsOpen U ∧ c ∈ U ∧ ∀ d ∈ U, ¬ Exp.Hyperbolic d

end Specs.YeChenExp.Deformation

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

namespace Specs.YeChenExp.NoAttraction

/-- The Julia set of a nonzero exponential parameter with an attracting cycle
supports no invariant line field. -/
def no_invariant_line_field_of_hyperbolic_type : Prop :=
  ∀ c : Exp.Parameter, Exp.Hyperbolic c →
    ∀ μ : ℂ → ℂ, ¬ Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ

end Specs.YeChenExp.NoAttraction

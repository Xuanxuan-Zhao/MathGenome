import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Standing

namespace Specs.YeChenExp.SingularRecurrence

/-- Under the joint hypotheses of (6.1), the running minimum of the
positive-time singular orbit moduli tends to zero. -/
def singular_recurrence_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ), Standing.Standing_value c μ → Exp.Recurs c

end Specs.YeChenExp.SingularRecurrence

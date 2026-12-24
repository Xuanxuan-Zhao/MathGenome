import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

open Filter Function MeasureTheory Set

namespace Specs.YeChenExp.AccumulationRecurs

/-- If the orbits of a positive-area set carrying the invariant Julia line field
accumulate at zero, the infimum of the positive-time singular orbit moduli is zero. -/
def accumulation_implies_recurrence_type : Prop :=
  ∀ (c : Exp.Parameter) (μ : ℂ → ℂ) (E : Set ℂ),
    Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ →
    NullMeasurableSet E Base.planeArea →
    0 < Base.planeArea E →
    (∀ x ∈ E, ‖μ x‖ = 1 ∧ MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (Exp.f c)^[j] x)) →
    (⨅ j : {n : ℕ // 0 < n}, ‖Exp.a c j.val‖) = 0

end Specs.YeChenExp.AccumulationRecurs

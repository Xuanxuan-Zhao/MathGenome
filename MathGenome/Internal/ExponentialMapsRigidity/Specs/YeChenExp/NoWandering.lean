import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia

open Function

namespace Specs.YeChenExp.NoWandering

/-- The sequence of forward Fatou components through a Fatou point of a
nonzero-parameter exponential map has a repetition. -/
def no_wandering_type : Prop :=
  ∀ (c z : ℂ), c ≠ 0 → z ∈ Julia.Fatou c →
    ¬ Injective (fun j : ℕ => Julia.fatouComponent c ((Exp.f c)^[j] z))

end Specs.YeChenExp.NoWandering

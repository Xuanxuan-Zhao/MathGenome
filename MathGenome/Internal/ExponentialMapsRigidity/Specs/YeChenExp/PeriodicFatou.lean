import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.FatouComponents

open Set Function

namespace Specs.YeChenExp.PeriodicFatou

/-- If all periodic points of a nonzero exponential map repel, no Fatou
component is mapped into itself by a positive iterate. -/
def no_periodic_fatou_component_type : Prop :=
  ∀ (c : ℂ), c ≠ 0 →
    (∀ (n : ℕ) (p : ℂ), Exp.PeriodicPoint c n p → Exp.Repelling c n p) →
    ∀ z ∈ Julia.Fatou c, ∀ n : ℕ, 0 < n →
      ¬ MapsTo ((Exp.f c)^[n]) (Julia.fatouComponent c z) (Julia.fatouComponent c z)

end Specs.YeChenExp.PeriodicFatou

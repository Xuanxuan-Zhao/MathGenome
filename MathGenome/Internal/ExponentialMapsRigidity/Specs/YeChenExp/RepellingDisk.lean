import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp

namespace Specs.YeChenExp.RepellingDisk

open Metric

/-- On a relatively compact disk in the nonzero parameter plane which contains
no hyperbolic parameter, every periodic point is repelling. -/
def periodicPoints_repelling_on_disk_type : Prop :=
  ∀ (c₀ : ℂ) (R : ℝ), 0 < R → closedBall c₀ R ⊆ ({0} : Set ℂ)ᶜ →
    (∀ c : Exp.Parameter, (c : ℂ) ∈ ball c₀ R → ¬ Exp.Hyperbolic c) →
    ∀ c ∈ ball c₀ R, ∀ n z, Exp.PeriodicPoint c n z → Exp.Repelling c n z

end Specs.YeChenExp.RepellingDisk

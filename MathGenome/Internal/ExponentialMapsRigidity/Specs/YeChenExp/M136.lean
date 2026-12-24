import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MThreeLift
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Julia
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Field

open Filter MeasureTheory Set

namespace Specs.YeChenExp.M136

/-- Proposition 13.6. The set of source points is fixed across the sequence.
The existence part of the first-entry bound supplies accumulation at zero,
since entry is into arbitrarily small disks and the orbit never hits zero. -/
def threeMarked_obstruction_type : Prop :=
  ∀ (c : Exp.Parameter) (μ : ℂ → ℂ) (E : Set ℂ) (C : ℝ),
    Field.InvariantLineFieldOn (Exp.f c) (Julia.J c) μ →
    NullMeasurableSet E Base.planeArea →
    E ⊆ Julia.J c →
    Bornology.IsBounded E →
    0 < Base.planeArea E →
    (∀ x ∈ E, Field.IsLebesguePoint μ x ∧ ‖μ x‖ = 1) →
    (∃ r > (0 : ℝ), ∀ x ∈ E, r ≤ ‖x‖) →
    MThreeLift.FirstEntryBound c E C →
    ¬ ∃ s : ℕ → MThreeData.ThreeMarkedOrbitData, MThreeData.Admissible c atTop s

end Specs.YeChenExp.M136

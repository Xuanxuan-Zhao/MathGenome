import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Semicontinuity.Defs

namespace Specs.FourVolumeAnalysis.AN17

/-- AN17-C05-03, Ekeland's variational principle with arbitrary initial point. -/
def Ekeland : Prop :=
  ∀ {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    (Φ : M → ℝ), LowerSemicontinuous Φ → BddBelow (Set.range Φ) →
    ∀ ε : ℝ, 0 < ε → ∀ x₀ : M, ∃ z : M, Φ z ≤ Φ x₀ ∧
      ∀ y : M, y ≠ z → Φ z - ε * dist y z < Φ y

end Specs.FourVolumeAnalysis.AN17

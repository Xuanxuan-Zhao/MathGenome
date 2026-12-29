import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDual
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory
open scoped BoundedContinuousFunction NNReal
namespace A056.OT.Spec

def kantorovichDuality : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {c : X × Y → EReal} {b : ℝ},
    LowerSemicontinuous c → (∀ z, (b : EReal) ≤ c z) →
    kantorovich c μ ν = dualValue c μ ν ∧
    ∀ r : ℝ, (r : EReal) < kantorovich c μ ν →
      ∃ (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ) (L : ℝ≥0),
        DualFeasible c f g ∧ LipschitzWith L f ∧ LipschitzWith L g ∧
        r < dualObjective μ ν f g

end A056.OT.Spec

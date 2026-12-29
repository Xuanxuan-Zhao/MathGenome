import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntegralRules
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory Filter Topology
namespace A056.OT.Spec

def integral_le_liminf : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {p : ℕ → ProbabilityMeasure X} {q : ProbabilityMeasure X}
    {h : X → EReal} {b : ℝ},
    Tendsto p atTop (𝓝 q) → LowerSemicontinuous h → (∀ x, (b : EReal) ≤ h x) →
    integral (q : Measure X) h ≤ liminf (fun n => integral (p n : Measure X) h) atTop

end A056.OT.Spec

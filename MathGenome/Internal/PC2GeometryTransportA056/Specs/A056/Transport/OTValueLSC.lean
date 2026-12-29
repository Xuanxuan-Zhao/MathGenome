import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory Filter Topology
namespace A056.OT.Spec

def kantorovich_le_liminf : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    {μ : ℕ → ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure Y}
    {a : ProbabilityMeasure X} {b : ProbabilityMeasure Y}
    {c : X × Y → EReal} {r : ℝ},
    Tendsto μ atTop (𝓝 a) → Tendsto ν atTop (𝓝 b) →
    LowerSemicontinuous c → (∀ z, (r : EReal) ≤ c z) →
    kantorovich c a b ≤ liminf (fun n => kantorovich c (μ n) (ν n)) atTop

end A056.OT.Spec

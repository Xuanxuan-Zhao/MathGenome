import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData

open MeasureTheory Filter Topology
namespace A056.OT.Spec

def planRecovery : Prop :=
  ∀ {X Y : Type*}
    [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y] [Nonempty Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {m : ℕ → ProbabilityMeasure X} {n : ℕ → ProbabilityMeasure Y}
    {π : ProbabilityMeasure (X × Y)},
    Tendsto m atTop (𝓝 μ) → Tendsto n atTop (𝓝 ν) → π ∈ couplings μ ν →
    ∃ p : ℕ → ProbabilityMeasure (X × Y),
      (∀ j, p j ∈ couplings (m j) (n j)) ∧ Tendsto p atTop (𝓝 π)

end A056.OT.Spec

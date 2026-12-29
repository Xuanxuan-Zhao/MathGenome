import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData

open MeasureTheory Filter Topology

namespace A056.OT.Spec

def weakPairing : Prop :=
  ∀ {X : Type*} [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    {ν : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X},
    Tendsto ν atTop (𝓝 μ) →
    ∃ β : ℕ → ProbabilityMeasure (X × X),
      (∀ j, β j ∈ couplings (ν j) μ) ∧
      Tendsto (fun j => ∫ z, min 1 (dist z.1 z.2) ∂(β j : Measure (X × X))) atTop (𝓝 0)

end A056.OT.Spec

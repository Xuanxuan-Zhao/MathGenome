import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C01_02

open MeasureTheory
namespace A056.OT.Spec

def ae_eq_of_graphLaw_eq : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableEq Y]
    {μ : ProbabilityMeasure X} {T S : X → Y} (hT : Measurable T) (hS : Measurable S),
    graphLaw μ T hT = graphLaw μ S hS → T =ᵐ[(μ : Measure X)] S

def optimal_graph_uniqueness : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {c : X × Y → EReal},
    IsCost c → kantorovich c μ ν ≠ ⊤ → (∃ π, IsOptimalPlan c μ ν π) →
    (∀ π, IsOptimalPlan c μ ν π → ∃ T : X → Y, Measurable T ∧
      (π : Measure (X × Y)) {z | z.2 = T z.1} = 1) →
    (∃! π, IsOptimalPlan c μ ν π) ∧ monge c μ ν = kantorovich c μ ν ∧
    ∃ T : X → Y, ∃ hT : IsOptimalMap c μ ν T,
      IsOptimalPlan c μ ν (graphLaw μ T hT.1.1) ∧
      ∀ S : X → Y, IsOptimalMap c μ ν S → S =ᵐ[(μ : Measure X)] T

end A056.OT.Spec

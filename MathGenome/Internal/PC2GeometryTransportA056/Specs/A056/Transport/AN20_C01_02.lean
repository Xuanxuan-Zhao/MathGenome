import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C01_01

open MeasureTheory
open scoped ENNReal
namespace A056.OT.Spec

/- Convexity in the ambient space of measures, with nonnegative weights.
The measurable statements specialize to the Borel spaces of AN-20. -/
def couplings_convex : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {π ρ : ProbabilityMeasure (X × Y)}, π ∈ couplings μ ν → ρ ∈ couplings μ ν →
    ∀ a b : ℝ≥0∞, a + b = 1 → ∃ σ ∈ couplings μ ν,
      (σ : Measure (X × Y)) = a • (π : Measure (X × Y)) + b • (ρ : Measure (X × Y))

def prod_mem_couplings : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y),
    (⟨(μ : Measure X).prod (ν : Measure Y), inferInstance⟩ : ProbabilityMeasure (X × Y)) ∈
      couplings μ ν

def graphLaw_mem_couplings : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {T : X → Y} (hT : IsTransportMap μ ν T), graphLaw μ T hT.1 ∈ couplings μ ν

def planCost_graphLaw : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → EReal}, IsCost c → ∀ (μ : ProbabilityMeasure X)
    {T : X → Y} (hT : Measurable T), planCost c (graphLaw μ T hT) = mapCost c μ T

def kantorovich_le_monge : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → EReal}, IsCost c → ∀ (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y),
    kantorovich c μ ν ≤ monge c μ ν

def eq_graphLaw_of_full_mass : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {π : ProbabilityMeasure (X × Y)}
    {T : X → Y} (hT : Measurable T), π ∈ couplings μ ν →
    (π : Measure (X × Y)) {z | z.2 = T z.1} = 1 →
    π = graphLaw μ T hT ∧ IsTransportMap μ ν T

end A056.OT.Spec

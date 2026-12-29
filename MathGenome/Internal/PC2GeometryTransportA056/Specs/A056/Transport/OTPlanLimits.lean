import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData
import Mathlib.MeasureTheory.Measure.Prokhorov

open MeasureTheory Filter Topology
namespace A056.OT.Spec

def tightCouplings : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    {μ : ℕ → ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure Y}
    {a : ProbabilityMeasure X} {b : ProbabilityMeasure Y},
    Tendsto μ atTop (𝓝 a) → Tendsto ν atTop (𝓝 b) →
    IsTightMeasureSet {((π : ProbabilityMeasure (X × Y)) : Measure (X × Y)) |
      π ∈ ⋃ n, couplings (μ n) (ν n)}

def couplingSubseq : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    {μ : ℕ → ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure Y}
    {a : ProbabilityMeasure X} {b : ProbabilityMeasure Y},
    Tendsto μ atTop (𝓝 a) → Tendsto ν atTop (𝓝 b) →
    ∀ p : ℕ → ProbabilityMeasure (X × Y), (∀ n, p n ∈ couplings (μ n) (ν n)) →
    ∃ π ∈ couplings a b, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 π)

def couplingLimit : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    {μ : ℕ → ProbabilityMeasure X} {ν : ℕ → ProbabilityMeasure Y}
    {a : ProbabilityMeasure X} {b : ProbabilityMeasure Y},
    Tendsto μ atTop (𝓝 a) → Tendsto ν atTop (𝓝 b) →
    ∀ p : ℕ → ProbabilityMeasure (X × Y), (∀ n, p n ∈ couplings (μ n) (ν n)) →
    ∀ {φ : ℕ → ℕ}, StrictMono φ → ∀ {π : ProbabilityMeasure (X × Y)},
      Tendsto (p ∘ φ) atTop (𝓝 π) → π ∈ couplings a b

def compactCouplings : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (a : ProbabilityMeasure X) (b : ProbabilityMeasure Y), IsCompact (couplings a b)

def seqCompactCouplings : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (a : ProbabilityMeasure X) (b : ProbabilityMeasure Y), IsSeqCompact (couplings a b)

end A056.OT.Spec

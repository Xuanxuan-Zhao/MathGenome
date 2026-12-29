import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory
namespace A056.OT.Spec

def couplings_nonempty_seqCompact : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y),
    (couplings μ ν).Nonempty ∧ IsSeqCompact (couplings μ ν)

def exists_optimalPlan : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {c : X × Y → EReal} {b : ℝ},
    LowerSemicontinuous c → (∀ z, (b : EReal) ≤ c z) →
    ∃ π, IsOptimalPlan c μ ν π

def kantorovich_finite : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {c : X × Y → EReal} {b : ℝ},
    LowerSemicontinuous c → (∀ z, (b : EReal) ≤ c z) →
    (∃ π ∈ couplings μ ν, planCost c π < ⊤) →
    ⊥ < kantorovich c μ ν ∧ kantorovich c μ ν < ⊤

def optimalPlan_of_kantorovich_top : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {c : X × Y → EReal},
    kantorovich c μ ν = ⊤ → ∀ π ∈ couplings μ ν, IsOptimalPlan c μ ν π

end A056.OT.Spec

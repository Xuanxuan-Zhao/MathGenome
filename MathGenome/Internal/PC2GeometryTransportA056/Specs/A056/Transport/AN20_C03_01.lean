import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTPlanData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTQuadraticCycles
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.MeasureTheory.Measure.Support

open MeasureTheory
namespace A056.OT.Spec

def optimalCycles : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (π : ProbabilityMeasure (X × Y))
    {c : X × Y → EReal} {b : ℝ},
    LowerSemicontinuous c → (∀ z, (b : EReal) ≤ c z) →
    IsOptimalPlan c μ ν π → planCost c π ≠ ⊤ →
    ∃ Γ : Set (X × Y), MeasurableSet Γ ∧ (∀ᵐ z ∂(π : Measure (X × Y)), z ∈ Γ) ∧
      (∀ z ∈ Γ, c z ≠ ⊤ ∧ c z ≠ ⊥) ∧ CostCyclicallyMonotone c Γ

def optimalSupportCycles : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]
    [TopologicalSpace.SeparableSpace X] [TopologicalSpace.SeparableSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (π : ProbabilityMeasure (X × Y))
    {c : X × Y → ℝ} {b : ℝ},
    Continuous c → (∀ z, b ≤ c z) →
    IsOptimalPlan (fun z => (c z : EReal)) μ ν π →
    planCost (fun z => (c z : EReal)) π ≠ ⊤ →
    CostCyclicallyMonotone (fun z => (c z : EReal)) (π : Measure (X × Y)).support

def quadraticCycleEquivalence : Prop := OTQuadraticCyclesSpec.quadraticCycles

end A056.OT.Spec

import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTDual
import Mathlib.MeasureTheory.Measure.Support

open MeasureTheory
open scoped BoundedContinuousFunction
namespace A056.OT.Spec

def compactDualAttainment : Prop :=
  ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
    [Nonempty X] [Nonempty Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) (c : X × Y → ℝ),
    Continuous c →
    let C : X × Y → EReal := fun z => c z
    (∃ (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ), DualFeasible C f g ∧
      (dualObjective μ ν f g : EReal) = dualValue C μ ν ∧
      ∀ x, IsLeast (Set.range fun y => c (x,y) - g y) (f x)) ∧
    ∀ (f : X →ᵇ ℝ) (g : Y →ᵇ ℝ), DualFeasible C f g →
      (dualObjective μ ν f g : EReal) = dualValue C μ ν →
      IsClosed {z : X × Y | f z.1 + g z.2 = c z} ∧
      ∀ π ∈ couplings μ ν, IsOptimalPlan C μ ν π ↔
        (π : Measure (X × Y)).support ⊆ {z | f z.1 + g z.2 = c z}

end A056.OT.Spec

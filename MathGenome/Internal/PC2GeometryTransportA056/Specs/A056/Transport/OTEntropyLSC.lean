import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropy
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory
open scoped BoundedContinuousFunction

namespace A056.OT.Spec

def relativeEntropy_continuousTests : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ m : ProbabilityMeasure X),
    relativeEntropy μ m =
      ⨆ f : X →ᵇ ℝ, (((∫ x, f x ∂(μ : Measure X)) -
        Real.log (∫ x, Real.exp (f x) ∂(m : Measure X)) : ℝ) : EReal)

def lowerSemicontinuous_relativeEntropy : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X],
    LowerSemicontinuous (fun p : ProbabilityMeasure X × ProbabilityMeasure X =>
      relativeEntropy p.1 p.2)

end A056.OT.Spec

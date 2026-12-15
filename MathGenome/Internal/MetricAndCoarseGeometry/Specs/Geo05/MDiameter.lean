import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCD
import Mathlib.Topology.MetricSpace.Bounded

open MeasureTheory

namespace Specs.Geo05.MDiameter

universe u

/-- The positive-curvature diameter bound in D03.04. -/
def diameter_le_of_CD : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (K N : ℝ) (m : ProbabilityMeasure X), 0 < K →
    _root_.Geo05.Specs.MCD.cdValue K N m →
    Metric.diam (Set.univ : Set X) ≤ Real.pi * Real.sqrt ((N - 1) / K)

end Specs.Geo05.MDiameter

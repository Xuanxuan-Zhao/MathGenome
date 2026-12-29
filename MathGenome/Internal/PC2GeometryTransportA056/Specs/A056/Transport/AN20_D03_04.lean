import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_02
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Filter Topology MeasureTheory
namespace A056.OT.Spec

/-- AN-20, Theorem 3.4.4. The moving spaces have their own intrinsic metrics.
Geodesicity and full support on each moving space are included in WeakCDInfinity. -/
def compactStability : Prop :=
  ∀ {Z X : Type*} {Y : ℕ → Type*}
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [∀ j, MetricSpace (Y j)] [∀ j, CompactSpace (Y j)]
    [∀ j, MeasurableSpace (Y j)] [∀ j, BorelSpace (Y j)]
    {i : X → Z} {e : ∀ j, Y j → Z}, Isometry i → (∀ j, Isometry (e j)) →
    IsClosed (Set.range i) → (∀ j, IsClosed (Set.range (e j))) →
    Transport.IsGeodesicSpace X →
    ∀ (m : ProbabilityMeasure X) (n : ∀ j, ProbabilityMeasure (Y j)) (K : ℝ),
    m.toMeasure.IsOpenPosMeasure →
    Tendsto (fun j => Metric.hausdorffDist (Set.range (e j)) (Set.range i)) atTop (𝓝 0) →
    Tendsto (fun j => (n j).map (e j)) atTop (𝓝 (m.map i)) →
    (∀ j, WeakCDInfinity K (n j)) → WeakCDInfinity K m

end A056.OT.Spec

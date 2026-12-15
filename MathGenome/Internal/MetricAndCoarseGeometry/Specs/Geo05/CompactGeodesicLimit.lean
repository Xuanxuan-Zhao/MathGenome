import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.GH
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

namespace Specs.Geo05

universe u v

/-- A compact Gromov–Hausdorff limit of nonempty compact geodesic spaces is geodesic. -/
def GeodesicOfCompactGHConverges : Prop :=
  ∀ {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    [∀ i, CompactSpace (X i)] [CompactSpace Y] [∀ i, Nonempty (X i)] [Nonempty Y],
    (∀ i, _root_.Geo05.SegmentSpec.Geodesic (X i)) → CompactGHConverges X Y →
      _root_.Geo05.SegmentSpec.Geodesic Y

end Specs.Geo05

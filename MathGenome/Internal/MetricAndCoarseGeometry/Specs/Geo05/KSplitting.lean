import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KBusemann
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ProductMetric
import Mathlib.Topology.MetricSpace.ProperSpace

set_option autoImplicit false

namespace Geo05.SplittingSpec

universe u

/-- The zero level of the positive Busemann function, with the ambient metric. -/
def zeroLevel {X : Type u} [MetricSpace X] (γ : SegmentSpec.GeodesicLine X) : Set X :=
  {x | BusemannSpec.busemannPlus γ x = 0}

/-- C04.10. A unit-speed line splits off a real factor from a proper geodesic
CBB(0) space. The other factor is its positive Busemann zero level. -/
def lineSplitting : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X],
    SegmentSpec.Geodesic X → ComparisonSpec.cbb 0 X →
    ∀ (γ : SegmentSpec.GeodesicLine X),
      let Y := zeroLevel γ
      IsClosed Y ∧ SegmentSpec.GeodesicConvex Y ∧ ProperSpace Y ∧
      SegmentSpec.Geodesic Y ∧ ComparisonSpec.cbb 0 Y ∧
      ∃ (o : Y) (e : Specs.Geo05.ProductMetric.binaryProductValue Y ℝ ≃ᵢ X),
        (o : X) = γ.val 0 ∧
        (∀ t : ℝ, e (Specs.Geo05.ProductMetric.binaryPointValue o t) = γ.val t) ∧
        (∀ y : Y, e (Specs.Geo05.ProductMetric.binaryPointValue y (0 : ℝ)) = (y : X)) ∧
        (∀ (y : Y) (t : ℝ),
          BusemannSpec.busemannPlus γ (e (Specs.Geo05.ProductMetric.binaryPointValue y t)) = t)

end Geo05.SplittingSpec

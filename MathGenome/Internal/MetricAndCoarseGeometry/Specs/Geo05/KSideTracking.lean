import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison

set_option autoImplicit false

open Filter unitInterval
open scoped ENNReal Topology

namespace Specs.Geo05.KSideTracking

universe u

/-- In a sequence of CAT spaces, points with asymptotically prescribed
distances to two endpoints are tracked uniformly by the corresponding
fraction points of the joining segments. -/
def sideTrackingType : Prop :=
  ∀ {X : ℕ → Type u} [∀ i, MetricSpace (X i)] {k : ℝ},
    (∀ i, Geo05.ComparisonSpec.cat k (X i)) →
    ∀ (x y z : ∀ i, X i) (L : ℝ) (u : I),
      ENNReal.ofReal L < Specs.Geo05.KModels.DValue k →
      Tendsto (fun i => dist (x i) (y i)) atTop (𝓝 L) →
      Tendsto (fun i => dist (x i) (z i)) atTop (𝓝 ((u : ℝ) * L)) →
      Tendsto (fun i => dist (y i) (z i)) atTop (𝓝 ((1 - (u : ℝ)) * L)) →
      (∀ᶠ i in atTop, Nonempty (Geo05.SegmentSpec.GeodesicSegment (x i) (y i))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ p : Geo05.SegmentSpec.GeodesicSegment (x i) (y i),
          dist (p.val u) (z i) < ε

end Specs.Geo05.KSideTracking

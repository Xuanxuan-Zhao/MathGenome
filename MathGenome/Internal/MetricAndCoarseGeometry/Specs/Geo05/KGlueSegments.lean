import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSeam
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

/-! Geodesics in a metric gluing along complete convex subspaces. -/

open Function Metric Set unitInterval

namespace Geo05.GlueSegmentSpec

open SegmentSpec (GeodesicConvex GeodesicSegment)

def left_convex : Prop :=
  ∀ {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y]
    [Nonempty A] [CompleteSpace A] {i : A → X} {j : A → Y}
    (hi : Isometry i) (hj : Isometry j),
    GeodesicConvex (range j) → GeodesicConvex (range (toGlueL hi hj))

def right_convex : Prop :=
  ∀ {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y]
    [Nonempty A] [CompleteSpace A] {i : A → X} {j : A → Y}
    (hi : Isometry i) (hj : Isometry j),
    GeodesicConvex (range i) → GeodesicConvex (range (toGlueR hi hj))

def seam_convex : Prop :=
  ∀ {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y]
    [Nonempty A] [CompleteSpace A] {i : A → X} {j : A → Y}
    (hi : Isometry i) (hj : Isometry j),
    GeodesicConvex (range i) → GeodesicConvex (range j) →
      GeodesicConvex (range (toGlueL hi hj ∘ i))

/-- The times on the seam form a nonempty closed interval, possibly a singleton.
Endpoints may themselves be on the seam. -/
def seam_times : Prop :=
  ∀ {A X Y : Type*} [MetricSpace A] [MetricSpace X] [MetricSpace Y]
    [Nonempty A] [CompleteSpace A] {i : A → X} {j : A → Y}
    (hi : Isometry i) (hj : Isometry j),
    GeodesicConvex (range i) → GeodesicConvex (range j) →
    ∀ {x y : Metric.GlueSpace hi hj} (p : GeodesicSegment x y),
    let L := range (toGlueL hi hj)
    let R := range (toGlueR hi hj)
    (x ∈ L ∧ y ∈ R ∨ x ∈ R ∧ y ∈ L) →
    ∃ a b : I, a ≤ b ∧ p.val ⁻¹' range (toGlueL hi hj ∘ i) = Icc a b

end Geo05.GlueSegmentSpec

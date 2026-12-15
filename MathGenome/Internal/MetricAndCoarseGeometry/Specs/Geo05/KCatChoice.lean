import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison

/-! The chosen-segment form of the CAT(0) criterion. -/

set_option autoImplicit false

open unitInterval

namespace Geo05.KCatChoiceSpec

universe u

/-- Squared-distance comparison at every fraction of a given normalized segment. -/
def SegmentSquaredDistanceComparison {X : Type u} [MetricSpace X] {a b : X}
    (p : SegmentSpec.GeodesicSegment a b) : Prop :=
  ∀ (z : X) (t : I),
    dist z (p.val t) ^ 2 ≤
      (1 - (t : ℝ)) * dist z a ^ 2 + (t : ℝ) * dist z b ^ 2 -
        (t : ℝ) * (1 - (t : ℝ)) * dist a b ^ 2

/-- A segment satisfying squared-distance comparison is the only segment for its endpoints. -/
def eq_of_segmentSquaredDistanceComparison : Prop :=
  ∀ {X : Type u} [MetricSpace X] {a b : X} (p : SegmentSpec.GeodesicSegment a b),
    SegmentSquaredDistanceComparison p →
      ∀ q : SegmentSpec.GeodesicSegment a b, q = p

/-- One segment satisfying squared-distance comparison for each pair suffices for CAT(0). -/
def cat_zero_of_exists_segmentSquaredDistanceComparison : Prop :=
  ∀ {X : Type u} [MetricSpace X],
    (∀ a b : X, ∃ p : SegmentSpec.GeodesicSegment a b, SegmentSquaredDistanceComparison p) →
      ComparisonSpec.cat 0 X

end Geo05.KCatChoiceSpec

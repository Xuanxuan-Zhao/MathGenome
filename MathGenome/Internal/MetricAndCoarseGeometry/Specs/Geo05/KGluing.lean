import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSeam
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Intrinsic

/-! Reshetnyak gluing for CAT(0) spaces. -/

set_option autoImplicit false

open Metric Set

namespace Geo05.GluingSpec

universe u v w

/-- The metric quotient of two CAT(0) spaces along a nonempty complete
seam with convex isometric images is CAT(0). -/
def cat : Prop :=
  ∀ {A : Type u} {X : Type v} {Y : Type w}
    [MetricSpace A] [MetricSpace X] [MetricSpace Y] [Nonempty A] [CompleteSpace A],
    ComparisonSpec.cat 0 X → ComparisonSpec.cat 0 Y →
    ∀ {i : A → X} {j : A → Y} (hi : Isometry i) (hj : Isometry j),
      SegmentSpec.GeodesicConvex (range i) → SegmentSpec.GeodesicConvex (range j) →
      ComparisonSpec.cat 0 (GlueSpace hi hj)

/-- In the subspace presentation the quotient is CAT(0) for its induced
path metric, using the metrics inherited by the two convex subspaces. -/
def cat_lengthSpace_subspaces : Prop :=
  ∀ {X : Type v} {Y : Type w} [MetricSpace X] [MetricSpace Y]
    (S : Set X) (T : Set Y) [Nonempty S] [CompleteSpace S] [CompleteSpace T],
    ComparisonSpec.cat 0 X → ComparisonSpec.cat 0 Y →
    SegmentSpec.GeodesicConvex S → SegmentSpec.GeodesicConvex T →
    ∀ e : S ≃ᵢ T,
      let hi : Isometry ((↑) : S → X) := isometry_subtype_coe
      let hj : Isometry (fun a : S => (e a : Y)) := isometry_subtype_coe.comp e.isometry
      ComparisonSpec.cat 0 (GlueSpace hi hj) ∧
        _root_.Specs.Geo05.Intrinsic.lengthSpaceValue (GlueSpace hi hj)

end Geo05.GluingSpec

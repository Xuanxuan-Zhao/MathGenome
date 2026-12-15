import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalSegments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.PathOps

/-! Length and global minimizing properties of constant-speed local geodesics. -/

open Set unitInterval
open scoped NNReal ENNReal

namespace Geo05.LocalJoinSpec

universe u

open LocalSegmentSpec (IsLocalGeodesicWithSpeed)
open LinearAlgebraicGroups.Geometry (IsGeodesicSegment)

def lipschitz : Prop :=
  ∀ {X : Type u} [MetricSpace X] {c : C(I, X)} {v : ℝ≥0},
    IsLocalGeodesicWithSpeed c v → LipschitzWith v c

def subpathLength : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} (p : Path x y) {v : ℝ},
    IsLocalGeodesicWithSpeed p.toContinuousMap v → ∀ s t : I,
      Specs.Geo05.PathOps.lengthValue (p.subpath s t) =
        ENNReal.ofReal (v * |(s : ℝ) - (t : ℝ)|)

def length : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} (p : Path x y) {v : ℝ},
    IsLocalGeodesicWithSpeed p.toContinuousMap v →
      Specs.Geo05.PathOps.lengthValue p = ENNReal.ofReal v

def isGeodesicSegment : Prop :=
  ∀ {X : Type u} [MetricSpace X] {x y : X} (p : Path x y) {v : ℝ},
    IsLocalGeodesicWithSpeed p.toContinuousMap v → ComparisonSpec.cat 0 X →
      IsGeodesicSegment p ∧ dist x y = v

/-- The same minimizing identity holds on a subinterval lying in a CAT(0)
subset, in particular a CAT(0) ball with the restricted metric. -/
def distOnSubinterval : Prop :=
  ∀ {X : Type u} [MetricSpace X] {c : C(I, X)} {v : ℝ}
    (s t : I) (U : Set X), IsLocalGeodesicWithSpeed c v →
      ComparisonSpec.cat 0 U → MapsTo c (uIcc s t) U →
      dist (c s) (c t) = v * |(s : ℝ) - (t : ℝ)|

end Geo05.LocalJoinSpec

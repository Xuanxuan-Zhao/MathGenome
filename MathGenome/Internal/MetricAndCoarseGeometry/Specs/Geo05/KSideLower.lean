import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KModels
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

set_option autoImplicit false

open scoped ENNReal
open unitInterval

namespace Geo05.SideLowerSpec

universe u

open Specs.Geo05.KModels

def lowerSideComparisonOnType := ∀ {X : Type u} [MetricSpace X], ℝ → Set X → Prop

/-- Lower vertex-to-side comparison for segments contained in a subset, using
ambient distances. The model hinge at `x` uses the fraction `t` on `xy`
and the endpoint of `xz`. -/
def lowerSideComparisonOn {X : Type u} [MetricSpace X] (k : ℝ) (U : Set X) : Prop :=
  ∀ (x y z : X) (p : SegmentSpec.GeodesicSegment x y),
    (∀ t : I, p.val t ∈ U) → z ∈ U →
    ENNReal.ofReal (dist x y + dist y z + dist z x) < 2 * DValue k →
    ∀ t : I,
      sidePointDistanceValue k (dist x y) (dist x z) (dist y z) (t : ℝ) 1 ≤
        dist z (p.val t)

def lowerSideComparisonType := ℝ → (X : Type u) → [MetricSpace X] → Prop

/-- Lower vertex-to-side comparison on the entire space. -/
def lowerSideComparison (k : ℝ) (X : Type u) [MetricSpace X] : Prop :=
  lowerSideComparisonOn k (Set.univ : Set X)

end Geo05.SideLowerSpec

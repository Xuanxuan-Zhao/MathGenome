import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Segments

/-! Tripod triangles and real metric trees. -/

open Set unitInterval

namespace Geo05.TreeSpec

universe u

variable {X : Type u} [MetricSpace X]

/-- The graph of a side in arclength coordinates is the union of the graphs of
its two legs. The second leg is traversed from the branchpoint to the end vertex. -/
def IsTripod (T : SegmentSpec.GeodesicTriangle X) : Prop :=
  ∃ (b : X) (leg : ∀ i : Fin 3, SegmentSpec.GeodesicSegment (T.v i) b),
    (∀ i j : Fin 3, i ≠ j → range (leg i).val ∩ range (leg j).val = {b}) ∧
    ∀ i : Fin 3,
      let j := i + 1
      let L := dist (T.v i) (T.v j)
      let a := dist (T.v i) b
      let c := dist (T.v j) b
      L = a + c ∧
        range (fun t : I => ((t : ℝ) * L, (T.side i).val t)) =
          range (fun s : I => ((s : ℝ) * a, (leg i).val s)) ∪
          range (fun s : I => (L - (s : ℝ) * c, (leg j).val s))

/-- A geodesic metric space with unique segments and tripod triangles. -/
def IsRealTree (X : Type u) [MetricSpace X] : Prop :=
  SegmentSpec.Geodesic X ∧
    (∀ x y : X, Subsingleton (SegmentSpec.GeodesicSegment x y)) ∧
    ∀ T : SegmentSpec.GeodesicTriangle X, IsTripod T

def IsTripodType := ∀ {X : Type u} [MetricSpace X], SegmentSpec.GeodesicTriangle X → Prop

def IsRealTreeType := ∀ (X : Type u) [MetricSpace X], Prop

end Geo05.TreeSpec

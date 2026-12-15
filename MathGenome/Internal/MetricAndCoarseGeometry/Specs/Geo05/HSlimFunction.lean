import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlim

/-! The slimness of a labelled triangle and the perimeter slimness function in D02.04. -/

namespace Geo05.HSlimFunctionSpec

open Set

universe u

variable {X : Type u} [MetricSpace X]

def triangleSlimnessType := ∀ {X : Type u} [MetricSpace X],
  SegmentSpec.GeodesicTriangle X → ℝ

/-- The supremum of the distances from each side to the union of the other two. -/
noncomputable def triangleSlimness (T : SegmentSpec.GeodesicTriangle X) : ℝ :=
  sSup {r : ℝ | ∃ (i : Fin 3) (p : X), p ∈ HSlimSpec.triangleSide T i ∧
    r = Metric.infDist p (HSlimSpec.otherTriangleSides T i)}

def slimnessFunctionType := ∀ (X : Type u) [MetricSpace X], ℝ → ℝ

/-- The supremum of the slimnesses of all chosen triangles of perimeter at most `t`.
The perimeter parameter in the source is nonnegative. -/
noncomputable def slimnessFunction (X : Type u) [MetricSpace X] (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ T : SegmentSpec.GeodesicTriangle X,
    SegmentSpec.GeodesicTriangle.perimeter T ≤ t ∧ r = triangleSlimness T}

def perimeter_mem_upperBounds_triangleSlimness : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : SegmentSpec.GeodesicTriangle X),
    SegmentSpec.GeodesicTriangle.perimeter T ∈
      upperBounds {r : ℝ | ∃ (i : Fin 3) (p : X), p ∈ HSlimSpec.triangleSide T i ∧
        r = Metric.infDist p (HSlimSpec.otherTriangleSides T i)}

def mem_upperBounds_slimnessFunction : Prop :=
  ∀ (X : Type u) [MetricSpace X] (t : ℝ),
    t ∈ upperBounds {r : ℝ | ∃ T : SegmentSpec.GeodesicTriangle X,
      SegmentSpec.GeodesicTriangle.perimeter T ≤ t ∧ r = triangleSlimness T}

end Geo05.HSlimFunctionSpec

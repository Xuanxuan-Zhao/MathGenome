import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlim
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HTripod

/-! Comparison tripods for labelled geodesic triangles. -/

open Set unitInterval

namespace Geo05

universe u

noncomputable section

variable {X : Type u} [MetricSpace X]

abbrev tripodLegLength (T : GeodesicTriangle X) (i : Fin 3) : ℝ :=
  HTripodSpec.tripodLegLength T i

abbrev MetricTripod (T : GeodesicTriangle X) :=
  HTripodSpec.MetricTripod T

abbrev tripodLegPoint (T : GeodesicTriangle X) (i : Fin 3)
    (r : Icc 0 (tripodLegLength T i)) : MetricTripod T :=
  HTripodSpec.tripodLegPoint T i r

abbrev TriangleSideParameter (T : GeodesicTriangle X) :=
  HTripodSpec.TriangleSideParameter T

abbrev triangleSidePoint (T : GeodesicTriangle X) (p : TriangleSideParameter T) : X :=
  HTripodSpec.triangleSidePoint T p

abbrev tripodComparison (T : GeodesicTriangle X)
    (p : TriangleSideParameter T) : MetricTripod T :=
  HTripodSpec.tripodComparison T p

abbrev TripodFiberBound (T : GeodesicTriangle X) (τ : ℝ) : Prop :=
  HTripodSpec.TripodFiberBound T τ

abbrev UniformTripodFiberBound (X : Type u) [MetricSpace X] (τ : ℝ) : Prop :=
  HTripodSpec.UniformTripodFiberBound X τ

/-- Evaluation in arclength agrees with the shared unit-speed segment construction. -/
theorem triangleSidePoint_eq_toUnitSegment (T : GeodesicTriangle X) (i : Fin 3)
    (r : SegmentSpec.ArcInterval (T.v i) (T.v (i + 1))) :
    triangleSidePoint T ⟨i, r⟩ = (GeodesicSegment.toUnitSegment (T.side i)).val r :=
  rfl

/-- Normalized evaluation and arclength evaluation give the same point, also at length zero. -/
theorem triangleSidePoint_arcParameter (T : GeodesicTriangle X) (i : Fin 3) (s : I) :
    triangleSidePoint T ⟨i, SegmentSpec.arcParameter (T.v i) (T.v (i + 1)) s⟩ =
      (T.side i).val s := by
  rw [triangleSidePoint_eq_toUnitSegment]
  exact congrArg (fun p : GeodesicSegment (T.v i) (T.v (i + 1)) => p.val s)
    ((UnitSegment.equivGeodesicSegment (T.v i) (T.v (i + 1))).apply_symm_apply (T.side i))

/-- Distances in the tripod are the sum of the coordinate distances. -/
theorem dist_metricTripod {T : GeodesicTriangle X} (p q : MetricTripod T) :
    dist p q = ∑ i : Fin 3, dist (p.val i) (q.val i) :=
  PiLp.dist_eq_of_L1 p.val q.val

end

end Geo05

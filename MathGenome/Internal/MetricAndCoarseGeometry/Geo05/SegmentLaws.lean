import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.SegmentLaws
import Mathlib.Tactic.Linarith

/-! Parameter and restriction laws for metric geodesics. -/

open Set unitInterval
open scoped NNReal

namespace Geo05.SegmentLaws

universe u v

variable {X : Type u} [MetricSpace X] {x y : X}

open SegmentSpec (ArcInterval arcStart arcParameter)
open LinearAlgebraicGroups.Geometry (IsGeodesicSegment IsGeodesicSpace)
open LinearAlgebraicGroups.Geometry.GeodesicSegment (subpath reverse mapIsometry)

theorem segment_equiv (x y : X) : ∃ e : UnitSegment x y ≃ GeodesicSegment x y,
    (∀ (p : UnitSegment x y) (t : I), (e p).val t = p.val (arcParameter x y t)) ∧
    (∀ (q : GeodesicSegment x y) (t : I), (e.symm q).val (arcParameter x y t) = q.val t) := by
  obtain ⟨e, he⟩ := Geo05.segment_equiv x y
  exact ⟨e, he, fun q t => (he (e.symm q) t).symm.trans
    (congrArg (fun p : GeodesicSegment x y => p.val t) (e.apply_symm_apply q))⟩

theorem constant_segments (x : X) :
    (∀ (p : UnitSegment x x) (r : ArcInterval x x), p.val r = x) ∧
    (∀ (q : GeodesicSegment x x) (t : I), q.val t = x) := by
  constructor
  · intro p r
    have hr : r = arcStart x x := Subtype.ext <|
      le_antisymm (r.property.2.trans_eq (dist_self x)) r.property.1
    rw [hr]
    exact p.property.2.1
  · intro q t
    apply dist_eq_zero.mp
    calc
      dist (q.val t) x = dist (q.val t) (q.val 0) :=
        congrArg (dist (q.val t)) q.val.source.symm
      _ = 0 := by rw [q.property, dist_self, mul_zero]

theorem geodesic_iff_normalized :
    Geodesic X ↔ ∀ x y : X, Nonempty (GeodesicSegment x y) :=
  Geo05.geodesic_iff_normalized

theorem geodesic_iff_isGeodesicSpace [Nonempty X] : Geodesic X ↔ IsGeodesicSpace X := by
  rw [geodesic_iff_normalized]
  exact ⟨fun h => ⟨inferInstance, h⟩, And.right⟩

theorem subpath_apply (p : GeodesicSegment x y) (s t r : I) :
    (subpath p s t).val r = p.val (Icc.convexComb s t r) :=
  rfl

theorem reverse_apply (p : GeodesicSegment x y) (t : I) :
    (reverse p).val t = p.val (σ t) :=
  rfl

theorem mapIsometry_apply {Y : Type v} [MetricSpace Y] {f : X → Y} (hf : Isometry f)
    {a b : X} (p : GeodesicSegment a b) (t : I) : (mapIsometry hf p).val t = f (p.val t) :=
  rfl

theorem dist_source (p : GeodesicSegment x y) (t : I) :
    dist x (p.val t) = (t : ℝ) * dist x y :=
  LinearAlgebraicGroups.Geometry.GeodesicSegment.dist_source p t

theorem dist_target (p : GeodesicSegment x y) (t : I) :
    dist (p.val t) y = (1 - (t : ℝ)) * dist x y :=
  LinearAlgebraicGroups.Geometry.GeodesicSegment.dist_target p t

/-- A path whose Lipschitz bound is attained at its endpoints has constant metric speed. -/
theorem isGeodesicSegment_of_lipschitz (p : Path x y) {L : ℝ≥0}
    (hp : LipschitzWith L p) (hL : (L : ℝ) = dist x y) : IsGeodesicSegment p := by
  have bound (s t : I) : dist (p s) (p t) ≤ dist s t * dist x y := by
    simpa only [hL, mul_comm] using hp.dist_le_mul s t
  have ordered (s t : I) (hst : (s : ℝ) ≤ (t : ℝ)) :
      dist (p s) (p t) = dist s t * dist x y := by
    -- Bound the two outer legs of the path from its source to its target.
    have start := bound 0 s
    have finish := bound t 1
    have endpoints : dist x y ≤ dist x (p s) + dist (p s) (p t) + dist (p t) y :=
      (dist_triangle x (p t) y).trans (add_le_add_left (dist_triangle x (p s) (p t)) _)
    have d₀ : dist (0 : I) s = (s : ℝ) := by
      change |0 - (s : ℝ)| = _
      rw [zero_sub, abs_neg, abs_of_nonneg s.property.1]
    have d₁ : dist t (1 : I) = 1 - (t : ℝ) := by
      change |(t : ℝ) - 1| = _
      rw [abs_of_nonpos (sub_nonpos.mpr t.property.2), neg_sub]
    have dst : dist s t = (t : ℝ) - (s : ℝ) := by
      change |(s : ℝ) - (t : ℝ)| = _
      rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    rw [p.source, d₀] at start
    rw [p.target, d₁] at finish
    apply le_antisymm (bound s t)
    rw [dst, sub_mul]
    rw [sub_mul, one_mul] at finish
    linarith only [start, finish, endpoints]
  intro s t
  rcases le_total (s : ℝ) (t : ℝ) with hst | hts
  · exact ordered s t hst
  · rw [dist_comm (p s) (p t), dist_comm s t]
    exact ordered t s hts

end Geo05.SegmentLaws

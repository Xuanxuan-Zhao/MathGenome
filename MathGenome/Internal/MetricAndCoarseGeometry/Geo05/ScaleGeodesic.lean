import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ScaleMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ScaleGeodesic

/-! Transport of geodesics to and from a positive rescaling. -/

open unitInterval
open LinearAlgebraicGroups.Geometry (IsGeodesicSegment)

namespace Geo05.ScaleGeodesic

variable {X : Type*} [MetricSpace X] {r : ℝ}

/-- The canonical point correspondence transports paths and preserves their
constant-speed segment property. -/
theorem path_equiv (hr : 0 < r) (x y : X) :
    let e := Scaled.equiv X r hr
    ∃ E : Path x y ≃ Path (e x) (e y),
      (∀ (p : Path x y) (t : I), E p t = e (p t)) ∧
      (∀ p : Path x y, IsGeodesicSegment (E p) ↔ IsGeodesicSegment p) := by
  let e := Scaled.equiv X r hr
  have forward : LipschitzWith ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ e :=
    LipschitzWith.of_dist_le_mul fun a b => by
      change dist (e a) (e b) ≤ r⁻¹ * dist a b
      rw [Scaled.dist_equiv, div_eq_inv_mul]
  have backward : LipschitzWith ⟨r, hr.le⟩ e.symm :=
    LipschitzWith.of_dist_le_mul fun a b => by
      change dist a.unscaled b.unscaled ≤ r * dist a b
      rw [Scaled.dist_eq, mul_comm r, div_mul_cancel₀ _ hr.ne']
  let E : Path x y ≃ Path (e x) (e y) :=
    { toFun := fun p => p.map forward.continuous
      invFun := fun q => q.map backward.continuous
      left_inv := fun p => Path.ext (funext fun t => e.symm_apply_apply (p t))
      right_inv := fun q => Path.ext (funext fun t => e.apply_symm_apply (q t)) }
  refine ⟨E, fun _ _ => rfl, fun p => ?_⟩
  have h (s t : I) :
      dist (E p s) (E p t) = dist s t * dist (e x) (e y) ↔
        dist (p s) (p t) = dist s t * dist x y := by
    change dist (e (p s)) (e (p t)) = dist s t * dist (e x) (e y) ↔ _
    rw [Scaled.dist_equiv, Scaled.dist_equiv, ← mul_div_assoc, div_left_inj' hr.ne']
  exact forall_congr' fun s => forall_congr' fun t => h s t

/-- The path equivalence restricts to normalized segments with the same evaluations
under the canonical correspondence of points. -/
theorem segment_equiv (hr : 0 < r) (x y : X) :
    let e := Scaled.equiv X r hr
    ∃ E : GeodesicSegment x y ≃ GeodesicSegment (e x) (e y),
      ∀ (p : GeodesicSegment x y) (t : I), (E p).val t = e (p.val t) := by
  obtain ⟨E, hEval, hSegment⟩ := path_equiv hr x y
  exact ⟨E.subtypeEquiv (fun p => (hSegment p).symm), fun p t => hEval p.val t⟩

/-- Positive rescaling preserves geodesicity, including for empty spaces. -/
theorem geodesic_iff (hr : 0 < r) : Geodesic (Scaled X r hr) ↔ Geodesic X := by
  simp only [SegmentLaws.geodesic_iff_normalized]
  constructor
  · intro h x y
    obtain ⟨E, _⟩ := segment_equiv hr x y
    exact (h _ _).map E.symm
  · intro h a b
    rcases (Scaled.equiv X r hr).surjective a with ⟨x, rfl⟩
    rcases (Scaled.equiv X r hr).surjective b with ⟨y, rfl⟩
    obtain ⟨E, _⟩ := segment_equiv hr x y
    exact (h x y).map E

end Geo05.ScaleGeodesic

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C05_07
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_HyperbolicSides
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_HyperbolicAngles

set_option autoImplicit false

namespace JointGeometry.HyperbolicTriangle

open SpaceFormSpecs (Hyperboloid lorentz)
open HyperbolicSides (angle side)
open HyperbolicAngleSpecs (vertexAngle)
open Real (arcosh)

private theorem vertexDet_eq (p q r : Hyperboloid 2) :
    HyperbolicAngleSpecs.vertexDet p q r =
      HyperbolicSideSpecs.vertexDet p.val q.val r.val := by
  change HyperbolicAngleSpecs.vertexDet p q r =
    Matrix.det !![p.val.2, q.val.2, r.val.2;
      p.val.1 0, q.val.1 0, r.val.1 0; p.val.1 1, q.val.1 1, r.val.1 1]
  simp [HyperbolicAngleSpecs.vertexDet, Matrix.det_fin_three]
  ring

private theorem vertexAngle_eq_angle {p q r : Hyperboloid 2}
    (hpq : p ≠ q) (hpr : p ≠ r) : vertexAngle p q r = angle p q r := by
  obtain ⟨e, f, he, hf, heq, hfr, hangle⟩ :=
    HyperbolicSides.angle_eq_tangent_angle p q r hpq hpr
  obtain ⟨_, heUnit, hq⟩ := HyperbolicSides.direction_spec p q hpq
  obtain ⟨_, hfUnit, hr⟩ := HyperbolicSides.direction_spec p r hpr
  rw [← heq] at heUnit hq
  rw [← hfr] at hfUnit hr
  exact (HyperbolicAngles.vertexAngle_eq_of_radial e f heUnit hfUnit
    (HyperbolicSides.side_pos hpq) (HyperbolicSides.side_pos hpr) hq hr he hf).trans hangle.symm

private theorem distinct_of_side_pos {p q : Hyperboloid 2} (h : 0 < side p q) :
    p ≠ q := by
  rintro rfl
  have hp : lorentz p.val p.val = -1 := by
    simpa only [SpaceFormSpecs.lorentz, one_pow] using p.property.1
  change 0 < arcosh (-lorentz p.val p.val) at h
  rw [hp, neg_neg, Real.arcosh_zero] at h
  exact (lt_irrefl 0) h

theorem trigonometric_laws : HyperbolicTriangleSpecs.trigonometric_lawsType := by
  intro S g C hS hg hC p q r h
  dsimp only
  have hp := (HyperbolicSides.noncollinear_iff_no_geodesic hS hg hC p q r).mpr h
  have hq := HyperbolicSides.noncollinear_cycle hp
  have hr := HyperbolicSides.noncollinear_cycle hq
  obtain ⟨haPos, _, _, haCos, _⟩ := HyperbolicSides.at_vertex p q r hp
  obtain ⟨hbPos, _, _, hbCos, _⟩ := HyperbolicSides.at_vertex q r p hq
  obtain ⟨hcPos, _, _, hcCos, _⟩ := HyperbolicSides.at_vertex r p q hr
  have hpq := distinct_of_side_pos hcPos
  have hqr := distinct_of_side_pos haPos
  have hrp := distinct_of_side_pos hbPos
  have hdet : HyperbolicAngleSpecs.vertexDet p q r ≠ 0 := by
    rw [vertexDet_eq]
    exact (HyperbolicSides.noncollinear_iff_det_ne_zero p q r).mp hp
  have hAngles := HyperbolicAngles.angle_cosine_laws hS hg hC p q r hdet
  dsimp only at hAngles
  rw [vertexAngle_eq_angle hpq hrp.symm, vertexAngle_eq_angle hqr hpq.symm,
    vertexAngle_eq_angle hrp hqr.symm] at hAngles
  have ha := HyperbolicSides.side_eq_distance hS hg hC q r
  have hb := HyperbolicSides.side_eq_distance hS hg hC r p
  have hc := HyperbolicSides.side_eq_distance hS hg hC p q
  rw [← ha, ← hb, ← hc] at hAngles ⊢
  exact ⟨haCos, hbCos, hcCos, hAngles.1, hAngles.2.1, hAngles.2.2,
    HyperbolicSides.sine_law p q r hp⟩

end JointGeometry.HyperbolicTriangle

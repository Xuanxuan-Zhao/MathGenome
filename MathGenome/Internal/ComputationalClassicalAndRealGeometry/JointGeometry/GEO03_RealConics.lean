import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! Standard real conics in orthonormal affine coordinates. -/

namespace JointGeometry.GEO03

open Set

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MetricSpace P] [NormedAddTorsor V P]

/-- The ellipse equation in a chart centered at the ellipse's center. -/
def ellipseBoundary (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ) : Set P :=
  {x | (e x 0)^2 / a^2 + (e x 1)^2 / b^2 = 1}

/-- The closed region of an ellipse with the same chart and semiaxes as its boundary. -/
def filledEllipse (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ) : Set P :=
  {x | (e x 0)^2 / a^2 + (e x 1)^2 / b^2 ≤ 1}

/-- The open region of an ellipse with the same chart and semiaxes as its boundary. -/
def ellipseInterior (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ) : Set P :=
  {x | (e x 0)^2 / a^2 + (e x 1)^2 / b^2 < 1}

/-- The hyperbola equation with the transverse axis in the first coordinate direction. -/
def hyperbolaLocus (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ) : Set P :=
  {x | (e x 0)^2 / a^2 - (e x 1)^2 / b^2 = 1}

/-- The parabola equation in a chart with origin at the vertex. -/
def parabolaLocus (e : P ≃ᵃⁱ[ℝ] E₂) (p : ℝ) : Set P :=
  {x | (e x 1)^2 = 4 * p * e x 0}

/-- An ellipse has positive ordered semiaxes in some orthonormal affine chart. -/
def IsEllipse (s : Set P) : Prop :=
  ∃ (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ), 0 < b ∧ b ≤ a ∧ s = ellipseBoundary e a b

/-- A hyperbola has two positive semiaxes in some orthonormal affine chart. -/
def IsHyperbola (s : Set P) : Prop :=
  ∃ (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ), 0 < a ∧ 0 < b ∧ s = hyperbolaLocus e a b

/-- A parabola has a positive focal parameter in some orthonormal affine chart. -/
def IsParabola (s : Set P) : Prop :=
  ∃ (e : P ≃ᵃⁱ[ℝ] E₂) (p : ℝ), 0 < p ∧ s = parabolaLocus e p

private theorem plane_norm_sq (z : E₂) : ‖z‖ ^ 2 = (z 0)^2 + (z 1)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private noncomputable def normalizeEllipse (e : P ≃ᵃⁱ[ℝ] E₂) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) : P ≃ₜ E₂ :=
  let coords := PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)
  let axes (i : Fin 2) := if i = 0 then a else b
  let divide := Homeomorph.piCongrRight fun i : Fin 2 =>
    Homeomorph.mulRight₀ (axes i)⁻¹ (inv_ne_zero (by
      by_cases hi : i = 0
      · simpa [axes, hi] using ha
      · simpa [axes, hi] using hb))
  e.toHomeomorph.trans (coords.trans (divide.trans coords.symm))

private theorem norm_sq_normalizeEllipse (e : P ≃ᵃⁱ[ℝ] E₂) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (x : P) :
    ‖normalizeEllipse e ha hb x‖ ^ 2 = (e x 0)^2 / a^2 + (e x 1)^2 / b^2 := by
  rw [plane_norm_sq]
  change (e x 0 * (if (0 : Fin 2) = 0 then a else b)⁻¹)^2 +
    (e x 1 * (if (1 : Fin 2) = 0 then a else b)⁻¹)^2 = _
  simp [div_eq_mul_inv, mul_pow]

theorem ellipse_regions (e : P ≃ᵃⁱ[ℝ] E₂) (a b : ℝ) (hb : 0 < b) (hab : b ≤ a) :
    interior (filledEllipse e a b) = ellipseInterior e a b ∧
    frontier (filledEllipse e a b) = ellipseBoundary e a b ∧
    closure (ellipseInterior e a b) = filledEllipse e a b := by
  let f := normalizeEllipse e (hb.trans_le hab).ne' hb.ne'
  have hnorm (x : P) : (e x 0)^2 / a^2 + (e x 1)^2 / b^2 = ‖f x‖ ^ 2 :=
    (norm_sq_normalizeEllipse e _ _ x).symm
  have hfilled : filledEllipse e a b = f ⁻¹' Metric.closedBall 0 1 := by
    ext x
    rw [filledEllipse, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right,
      hnorm x]
    simpa only [one_pow] using sq_le_sq₀ (norm_nonneg (f x)) zero_le_one
  have hinterior : ellipseInterior e a b = f ⁻¹' Metric.ball 0 1 := by
    ext x
    rw [ellipseInterior, mem_ofPred_eq, mem_preimage, Metric.mem_ball, dist_zero_right,
      hnorm x]
    simpa only [one_pow] using sq_lt_sq₀ (norm_nonneg (f x)) zero_le_one
  have hboundary : ellipseBoundary e a b = f ⁻¹' Metric.sphere 0 1 := by
    ext x
    rw [ellipseBoundary, mem_ofPred_eq, mem_preimage, Metric.mem_sphere, dist_zero_right,
      hnorm x]
    simpa only [one_pow] using sq_eq_sq₀ (norm_nonneg (f x)) zero_le_one
  rw [hfilled, hinterior, hboundary, ← f.preimage_interior, ← f.preimage_frontier,
    ← f.preimage_closure, interior_closedBall _ one_ne_zero, frontier_closedBall _ one_ne_zero,
    closure_ball _ one_ne_zero]
  exact ⟨rfl, rfl, rfl⟩

theorem ellipse_equal_axes (e : P ≃ᵃⁱ[ℝ] E₂) (r : ℝ) (hr : 0 < r) :
    ellipseBoundary e r r = Metric.sphere (e.symm 0) r ∧
    filledEllipse e r r = Metric.closedBall (e.symm 0) r ∧
    ellipseInterior e r r = Metric.ball (e.symm 0) r := by
  have hdist (x : P) : dist x (e.symm 0) = ‖e x‖ := by
    rw [← e.dist_map, e.apply_symm_apply, dist_zero_right]
  have hterm (x : P) : (e x 0)^2 / r^2 + (e x 1)^2 / r^2 = (dist x (e.symm 0))^2 / r^2 := by
    rw [hdist, plane_norm_sq, add_div]
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [ellipseBoundary, mem_ofPred_eq, Metric.mem_sphere, hterm x,
      div_eq_iff (pow_ne_zero _ hr.ne'), one_mul, sq_eq_sq₀ dist_nonneg hr.le]
  · ext x
    rw [filledEllipse, mem_ofPred_eq, Metric.mem_closedBall, hterm x,
      div_le_iff₀ (pow_pos hr _), one_mul, sq_le_sq₀ dist_nonneg hr.le]
  · ext x
    rw [ellipseInterior, mem_ofPred_eq, Metric.mem_ball, hterm x,
      div_lt_iff₀ (pow_pos hr _), one_mul, sq_lt_sq₀ dist_nonneg hr.le]

theorem circle_isEllipse (h : Module.finrank ℝ V = 2) (c : P) (r : ℝ) (hr : 0 < r) :
    IsEllipse (Metric.sphere c r) := by
  let : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by rw [h]; decide)
  let basis := (stdOrthonormalBasis ℝ V).reindex (finCongr h)
  let e := (AffineIsometryEquiv.vaddConst ℝ c).symm.trans basis.repr.toAffineIsometryEquiv
  have hc : e c = 0 := by simp [e]
  have hcenter : e.symm 0 = c := by rw [← hc, e.symm_apply_apply]
  exact ⟨e, r, r, hr, le_rfl, by rw [(ellipse_equal_axes e r hr).1, hcenter]⟩

end JointGeometry.GEO03

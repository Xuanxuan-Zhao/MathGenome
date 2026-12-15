import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KPlanes
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Tactic.LinearCombination

noncomputable section

open scoped RealInnerProductSpace UpperHalfPlane

namespace Geo05.KPlanes

abbrev sphericalDist (κ : ℝ) := Spec.sphericalDist κ
abbrev lorentz (κ : ℝ) := Spec.lorentz κ
abbrev hyperbolicDist (κ : ℝ) := Spec.hyperbolicDist κ
abbrev sphericalPolar (κ : ℝ) := Spec.sphericalPolar κ
abbrev hyperbolicPolar (κ : ℝ) := Spec.hyperbolicPolar κ
abbrev sphericalPole (κ : ℝ) := Spec.sphericalPole κ
abbrev hyperbolicPole (κ : ℝ) := Spec.hyperbolicPole κ
abbrev modelPlane (κ : ℝ) := Spec.modelPlane κ

private theorem sphericalDist_angle {κ : ℝ} (x y : Spherical κ) :
    sphericalDist κ x y = InnerProductGeometry.angle x.point y.point / Real.sqrt κ := by
  simp [Spec.sphericalDist, InnerProductGeometry.angle, x.unit, y.unit]

instance {κ : ℝ} [Fact (0 < κ)] : MetricSpace (Spherical κ) where
  dist := sphericalDist κ
  dist_self x := by
    have hx : x.point ≠ 0 := by
      intro h
      simpa [h] using x.unit
    rw [sphericalDist_angle, InnerProductGeometry.angle_self hx, zero_div]
  dist_comm x y := by
    rw [sphericalDist_angle, sphericalDist_angle, InnerProductGeometry.angle_comm]
  dist_triangle x y z := by
    simp only [sphericalDist_angle, ← add_div]
    exact div_le_div_of_nonneg_right (InnerProductGeometry.angle_le_angle_add_angle _ _ _)
      (Real.sqrt_nonneg _)
  eq_of_dist_eq_zero {x y} h := by
    rw [sphericalDist_angle, div_eq_zero_iff] at h
    have hκ : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.2 (Fact.out : 0 < κ)).ne'
    rcases InnerProductGeometry.angle_eq_zero_iff.mp (h.resolve_right hκ) with
      ⟨_, a, ha, hab⟩
    have hn := congrArg norm hab
    simp only [y.unit, norm_smul, x.unit, mul_one, Real.norm_eq_abs, abs_of_pos ha] at hn
    exact Spherical.ext (by simpa [← hn] using hab.symm)

theorem sphericalMetric : Spec.sphericalMetric := by
  intro κ hκ
  let : Fact (0 < κ) := ⟨hκ⟩
  exact ⟨inferInstance, rfl⟩

theorem sphericalPolarDist : Spec.sphericalPolarDist := by
  intro κ r s u v
  unfold Spec.sphericalDist
  congr 2
  simp only [Spec.sphericalPolar, WithLp.prod_inner_apply,
    RCLike.inner_apply, conj_trivial, real_inner_smul_left, real_inner_smul_right]
  ring

theorem hyperbolicPolarDist : Spec.hyperbolicPolarDist := by
  intro κ r s u v
  unfold Spec.hyperbolicDist Spec.lorentz
  simp only [Spec.hyperbolicPolar, real_inner_smul_left, real_inner_smul_right]
  ring_nf

theorem sphericalPoleDist : Spec.sphericalPoleDist := by
  intro κ r u hr hr'
  unfold Spec.sphericalDist
  rw [show ⟪(Spec.sphericalPole κ).point, (Spec.sphericalPolar κ r u).point⟫ = Real.cos r by
    simp [Spec.sphericalPole, Spec.sphericalPolar, WithLp.prod_inner_apply]]
  rw [Real.arccos_cos hr hr']

theorem hyperbolicPoleDist : Spec.hyperbolicPoleDist := by
  intro κ r u hr
  simp [Spec.hyperbolicDist, Spec.lorentz, Spec.hyperbolicPolar, Spec.hyperbolicPole,
    Real.arcosh_cosh hr]

theorem sphericalDilation : Spec.sphericalDilation := by
  intro κ hκ
  let R := (Real.sqrt κ)⁻¹
  have hR : 0 < R := inv_pos.mpr (Real.sqrt_pos.mpr hκ)
  have hR' : R ≠ 0 := hR.ne'
  let e : Spherical κ ≃ Metric.sphere (0 : Ambient) R :=
    { toFun := fun x => ⟨R • x.point, by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR,
          x.unit, mul_one]⟩
      invFun := fun x => ⟨R⁻¹ • x.val, by
        have hx := x.property
        rw [Metric.mem_sphere, dist_zero_right] at hx
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), hx, inv_mul_cancel₀ hR']⟩
      left_inv := fun x => Spherical.ext (by
        change R⁻¹ • (R • x.point) = x.point
        rw [smul_smul, inv_mul_cancel₀ hR', one_smul])
      right_inv := fun x => Subtype.ext (by
        change R • (R⁻¹ • x.val) = x.val
        rw [smul_smul, mul_inv_cancel₀ hR', one_smul]) }
  refine ⟨e, fun _ => rfl, fun x y => ?_⟩
  change Spec.sphericalDist κ x y = R * Real.arccos (⟪R • x.point, R • y.point⟫ / R ^ 2)
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← pow_two, mul_div_cancel_left₀]
  · simp [Spec.sphericalDist, div_eq_mul_inv, mul_comm, R]
  · positivity

private def light {κ : ℝ} (x : Hyperbolic κ) : ℝ := x.time - x.space 1

private theorem light_pos {κ : ℝ} (x : Hyperbolic κ) : 0 < light x := by
  have h := x.unit
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
  have hs : |x.space 1| ^ 2 < x.time ^ 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (x.space 0)]
  have ht := (sq_lt_sq₀ (abs_nonneg _) x.future.le).mp hs
  exact sub_pos.mpr ((le_abs_self _).trans_lt ht)

private theorem light_mul {κ : ℝ} (x : Hyperbolic κ) :
    (x.time + x.space 1) * light x = 1 + x.space 0 ^ 2 := by
  have h := x.unit
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h
  unfold light
  linarith only [show x.time ^ 2 - (x.space 0 ^ 2 + x.space 1 ^ 2) = 1 from h]

/-- The hyperboloid-to-upper-half-plane coordinates use the positive null
coordinate `t - v₁`. -/
def toHalfPlane {κ : ℝ} (x : Hyperbolic κ) : ℍ :=
  ⟨⟨x.space 0 / light x, 1 / light x⟩, one_div_pos.mpr (light_pos x)⟩

private theorem toHalfPlane_injective {κ : ℝ} :
    Function.Injective (toHalfPlane (κ := κ)) := by
  intro x y h
  have hb := congrArg UpperHalfPlane.im h
  change 1 / light x = 1 / light y at hb
  have hb' : light x = light y := by simpa only [one_div, inv_inj] using hb
  have ha := congrArg UpperHalfPlane.re h
  change x.space 0 / light x = y.space 0 / light y at ha
  rw [hb', div_left_inj' (light_pos y).ne'] at ha
  have hsum : x.time + x.space 1 = y.time + y.space 1 := by
    apply (mul_right_cancel₀ (light_pos y).ne')
    rw [← hb', light_mul, hb', light_mul, ha]
  unfold light at hb'
  apply Hyperbolic.ext
  · linarith
  · ext i
    fin_cases i
    · exact ha
    · change x.space 1 = y.space 1
      linarith

private theorem toHalfPlane_surjective {κ : ℝ} :
    Function.Surjective (toHalfPlane (κ := κ)) := by
  intro z
  let b := 1 / z.im
  let X := z.re * b
  let a := (1 + X ^ 2) / b
  have hb : 0 < b := one_div_pos.mpr z.im_pos
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a * b = 1 + X ^ 2 := div_mul_cancel₀ _ hb.ne'
  let x : Hyperbolic κ :=
    ⟨(a + b) / 2, WithLp.toLp 2 ![X, (a - b) / 2], by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      change ((a + b) / 2) ^ 2 - (X ^ 2 + ((a - b) / 2) ^ 2) = 1
      linarith only [hab], by positivity⟩
  have hx : light x = b := by
    change (a + b) / 2 - (a - b) / 2 = b
    ring
  refine ⟨x, UpperHalfPlane.ext_re_im ?_ ?_⟩
  · change X / light x = z.re
    rw [hx, mul_div_cancel_right₀ _ hb.ne']
  · change 1 / light x = z.im
    rw [hx]
    simp [b]

def halfPlaneEquiv (κ : ℝ) : Hyperbolic κ ≃ ℍ :=
  Equiv.ofBijective toHalfPlane ⟨toHalfPlane_injective, toHalfPlane_surjective⟩

private theorem cosh_dist_halfPlane {κ : ℝ} (x y : Hyperbolic κ) :
    Real.cosh (dist (toHalfPlane x) (toHalfPlane y)) = lorentz κ x y := by
  rw [UpperHalfPlane.cosh_dist']
  change (((x.space 0 / light x - y.space 0 / light y) ^ 2 +
    (1 / light x) ^ 2 + (1 / light y) ^ 2) / (2 * (1 / light x) * (1 / light y))) =
    x.time * y.time - ⟪x.space, y.space⟫
  have hinner : ⟪x.space, y.space⟫ = x.space 0 * y.space 0 + x.space 1 * y.space 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]
  rw [hinner]
  have hx : 2 * (x.time * y.time - (x.space 0 * y.space 0 + x.space 1 * y.space 1)) =
      (x.time + x.space 1) * light y + (y.time + y.space 1) * light x -
        2 * x.space 0 * y.space 0 := by
    unfold light
    ring
  apply (mul_right_cancel₀ (two_ne_zero (α := ℝ)))
  rw [mul_comm _ (2 : ℝ), mul_comm _ (2 : ℝ), hx]
  field_simp [(light_pos x).ne', (light_pos y).ne']
  linear_combination -(light y)^2 * light_mul x - (light x)^2 * light_mul y

theorem hyperbolicDist_halfPlane {κ : ℝ} (x y : Hyperbolic κ) :
    hyperbolicDist κ x y = dist (toHalfPlane x) (toHalfPlane y) / Real.sqrt (-κ) := by
  change Real.arcosh (lorentz κ x y) / _ = _
  rw [← cosh_dist_halfPlane, Real.arcosh_cosh dist_nonneg]

instance {κ : ℝ} [Fact (κ < 0)] : MetricSpace (Hyperbolic κ) where
  dist := hyperbolicDist κ
  dist_self x := by rw [hyperbolicDist_halfPlane, dist_self, zero_div]
  dist_comm x y := by simp only [hyperbolicDist_halfPlane, dist_comm]
  dist_triangle x y z := by
    simp only [hyperbolicDist_halfPlane, ← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (Real.sqrt_nonneg _)
  eq_of_dist_eq_zero h := by
    rw [hyperbolicDist_halfPlane, div_eq_zero_iff] at h
    have hκ : Real.sqrt (-κ) ≠ 0 := (Real.sqrt_pos.2 (neg_pos.mpr Fact.out)).ne'
    exact toHalfPlane_injective (eq_of_dist_eq_zero (h.resolve_right hκ))

theorem hyperbolicMetric : Spec.hyperbolicMetric := by
  intro κ hκ
  let : Fact (κ < 0) := ⟨hκ⟩
  exact ⟨inferInstance, rfl⟩

theorem hyperbolicHalfPlane : Spec.hyperbolicHalfPlane := by
  intro κ _
  exact ⟨halfPlaneEquiv κ, hyperbolicDist_halfPlane⟩

instance (κ : ℝ) : MetricSpace (modelPlane κ) := by
  unfold modelPlane Spec.modelPlane
  split
  · infer_instance
  · rename_i hκ
    split
    · rename_i hp
      letI : Fact (0 < κ) := ⟨hp⟩
      infer_instance
    · rename_i hp
      letI : Fact (κ < 0) := ⟨lt_of_le_of_ne (le_of_not_gt hp) hκ⟩
      infer_instance

end Geo05.KPlanes

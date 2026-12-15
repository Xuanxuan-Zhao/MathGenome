import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KPlanes
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLorentz
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Tactic.LinearCombination

noncomputable section

open scoped RealInnerProductSpace

namespace Geo05.KLorentz

open KPlanes

private theorem normSq (v : Flat) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem innerCoords (v w : Flat) : ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, mul_comm]

private theorem one_le_time {κ : ℝ} (x : Hyperbolic κ) : 1 ≤ x.time :=
  (sq_le_sq₀ zero_le_one x.future.le).mp (by linarith [x.unit, sq_nonneg ‖x.space‖])

private theorem abs_space_lt_time {κ : ℝ} (x : Hyperbolic κ) : |x.space 0| < x.time := by
  apply (sq_lt_sq₀ (abs_nonneg _) x.future.le).mp
  rw [sq_abs]
  have h := x.unit
  rw [normSq] at h
  linarith [sq_nonneg (x.space 1)]

private theorem boostTime_pos {κ : ℝ} (r : ℝ) (x : Hyperbolic κ) :
    0 < x.time * Real.cosh r + x.space 0 * Real.sinh r := by
  have hc := Real.cosh_pos r
  have hs : |Real.sinh r| ≤ Real.cosh r := by
    apply (sq_le_sq₀ (abs_nonneg _) hc.le).mp
    rw [sq_abs]
    linarith [Real.cosh_sq_sub_sinh_sq r]
  have hprod : |x.space 0| * |Real.sinh r| < x.time * Real.cosh r :=
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right (abs_space_lt_time x) hc)
  rw [← abs_mul] at hprod
  linarith [neg_abs_le (x.space 0 * Real.sinh r)]

private def boostPoint {κ : ℝ} (r : ℝ) (x : Hyperbolic κ) : Hyperbolic κ where
  time := x.time * Real.cosh r + x.space 0 * Real.sinh r
  space := WithLp.toLp 2 ![x.space 0 * Real.cosh r + x.time * Real.sinh r, x.space 1]
  unit := by
    rw [normSq]
    change (x.time * Real.cosh r + x.space 0 * Real.sinh r) ^ 2 -
      ((x.space 0 * Real.cosh r + x.time * Real.sinh r) ^ 2 + x.space 1 ^ 2) = 1
    have h := x.unit
    rw [normSq] at h
    linear_combination h + (x.time ^ 2 - x.space 0 ^ 2) * Real.cosh_sq_sub_sinh_sq r
  future := boostTime_pos r x

private theorem boostPoint_coordinates {κ : ℝ} (r : ℝ) (x : Hyperbolic κ) :
    (boostPoint r x).time = x.time * Real.cosh r + x.space 0 * Real.sinh r ∧
    (boostPoint r x).space 0 = x.space 0 * Real.cosh r + x.time * Real.sinh r ∧
    (boostPoint r x).space 1 = x.space 1 :=
  ⟨rfl, rfl, rfl⟩

private theorem boostPoint_neg_cancel {κ : ℝ} (r : ℝ) (x : Hyperbolic κ) :
    boostPoint (-r) (boostPoint r x) = x := by
  rcases boostPoint_coordinates r x with ⟨ht, h₀, h₁⟩
  rcases boostPoint_coordinates (-r) (boostPoint r x) with ⟨kt, k₀, k₁⟩
  apply Hyperbolic.ext
  · rw [kt, ht, h₀, Real.cosh_neg, Real.sinh_neg]
    linear_combination x.time * Real.cosh_sq_sub_sinh_sq r
  · ext i
    fin_cases i
    · change (boostPoint (-r) (boostPoint r x)).space 0 = x.space 0
      rw [k₀, h₀, ht, Real.cosh_neg, Real.sinh_neg]
      linear_combination (x.space 0) * Real.cosh_sq_sub_sinh_sq r
    · exact k₁.trans h₁

/-- The boost of rapidity `r` in the first spatial coordinate. -/
def boost (κ r : ℝ) : Hyperbolic κ ≃ Hyperbolic κ where
  toFun := boostPoint r
  invFun := boostPoint (-r)
  left_inv := boostPoint_neg_cancel r
  right_inv x := by simpa only [neg_neg] using boostPoint_neg_cancel (-r) x

theorem boost_coordinates (κ r : ℝ) : Spec.HasBoostCoordinates r (boost κ r) :=
  boostPoint_coordinates r

theorem boost_preserves (κ r : ℝ) : Spec.PreservesLorentz (boost κ r) := by
  intro x y
  rcases boost_coordinates κ r x with ⟨xt, x₀, x₁⟩
  rcases boost_coordinates κ r y with ⟨yt, y₀, y₁⟩
  unfold KPlanes.Spec.lorentz
  rw [innerCoords, innerCoords, xt, x₀, x₁, yt, y₀, y₁]
  linear_combination (x.time * y.time - x.space 0 * y.space 0) * Real.cosh_sq_sub_sinh_sq r

theorem boostExists : Spec.boostExists :=
  fun κ r => ⟨boost κ r, boost_coordinates κ r, boost_preserves κ r⟩

private def spatialPoint {κ : ℝ} (A : Flat ≃ₗᵢ[ℝ] Flat) (x : Hyperbolic κ) : Hyperbolic κ :=
  ⟨x.time, A x.space, by rw [A.norm_map]; exact x.unit, x.future⟩

/-- Extend an orthogonal transformation of the spatial plane to the future sheet. -/
def spatial (κ : ℝ) (A : Flat ≃ₗᵢ[ℝ] Flat) : Hyperbolic κ ≃ Hyperbolic κ where
  toFun := spatialPoint A
  invFun := spatialPoint A.symm
  left_inv x := Hyperbolic.ext rfl (A.symm_apply_apply x.space)
  right_inv x := Hyperbolic.ext rfl (A.apply_symm_apply x.space)

theorem spatial_coordinates (κ : ℝ) (A : Flat ≃ₗᵢ[ℝ] Flat) :
    Spec.HasSpatialCoordinates A (spatial κ A) :=
  fun _ => ⟨rfl, rfl⟩

theorem spatial_preserves (κ : ℝ) (A : Flat ≃ₗᵢ[ℝ] Flat) :
    Spec.PreservesLorentz (spatial κ A) := by
  intro x y
  change x.time * y.time - ⟪A x.space, A y.space⟫ = x.time * y.time - ⟪x.space, y.space⟫
  rw [A.inner_map_map]

theorem spatial_pole (κ : ℝ) (A : Flat ≃ₗᵢ[ℝ] Flat) :
    spatial κ A (hyperbolicPole κ) = hyperbolicPole κ :=
  Hyperbolic.ext rfl (A.map_zero)

theorem spatialExists : Spec.spatialExists :=
  fun κ A => ⟨spatial κ A, spatial_coordinates κ A, spatial_preserves κ A, spatial_pole κ A⟩

private def axis : Direction :=
  ⟨EuclideanSpace.single 0 1, by simp [EuclideanSpace.single, PiLp.norm_single]⟩

theorem polarRepresentation : Spec.polarRepresentation := by
  intro κ x
  have ht := one_le_time x
  have hs : Real.sinh (Real.arcosh x.time) = ‖x.space‖ := by
    rw [Real.sinh_arcosh ht, show x.time ^ 2 - 1 = ‖x.space‖ ^ 2 by linarith [x.unit],
      Real.sqrt_sq (norm_nonneg _)]
  have hspace : ∃ u : Direction, ‖x.space‖ • u.val = x.space := by
    by_cases h : x.space = 0
    · exact ⟨axis, by simp [h]⟩
    have hn := norm_pos_iff.mpr h
    refine ⟨⟨‖x.space‖⁻¹ • x.space, ?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    · rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  obtain ⟨u, hu⟩ := hspace
  refine ⟨u, Real.arcosh_nonneg ht, Hyperbolic.ext (Real.cosh_arcosh ht) ?_⟩
  change Real.sinh (Real.arcosh x.time) • u.val = x.space
  rwa [hs]

theorem polarRadius : Spec.polarRadius :=
  fun _ _ _ hr => Real.arcosh_cosh hr

theorem polarDirectionUnique : Spec.polarDirectionUnique := by
  intro κ r u v hr h
  have hn : Real.sinh r ≠ 0 := (Real.sinh_pos_iff.mpr hr).ne'
  have hs : Real.sinh r • u.val = Real.sinh r • v.val := congrArg Hyperbolic.space h
  apply Subtype.ext
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using
    congrArg (fun w : Flat => (Real.sinh r)⁻¹ • w) hs

theorem polarZero : Spec.polarZero := by
  intro κ u
  apply Hyperbolic.ext
  · exact Real.cosh_zero
  · change Real.sinh 0 • u.val = 0
    rw [Real.sinh_zero, zero_smul]

private theorem boost_pole (κ r : ℝ) :
    boost κ r (hyperbolicPole κ) = hyperbolicPolar κ r axis := by
  rcases boost_coordinates κ r (hyperbolicPole κ) with ⟨ht, h₀, h₁⟩
  apply Hyperbolic.ext
  · rw [ht]
    simp [KPlanes.Spec.hyperbolicPole, KPlanes.Spec.hyperbolicPolar]
  · ext i
    fin_cases i
    · change (boost κ r (hyperbolicPole κ)).space 0 =
        Real.sinh r * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
      rw [h₀]
      simp [KPlanes.Spec.hyperbolicPole]
    · change (boost κ r (hyperbolicPole κ)).space 1 =
        Real.sinh r * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1
      rw [h₁]
      simp [KPlanes.Spec.hyperbolicPole, EuclideanSpace.single]

theorem poleOrbit : Spec.poleOrbit := by
  intro κ x
  obtain ⟨u, hr, hx⟩ := polarRepresentation κ x
  let r := Real.arcosh x.time
  let A : Flat ≃ₗᵢ[ℝ] Flat := (ℝ ∙ (axis.val - u.val))ᗮ.reflection
  have hu : A axis.val = u.val :=
    Submodule.reflection_sub (axis.property.trans u.property.symm)
  refine ⟨r, A, boost κ r, spatial κ A, hr, boost_coordinates κ r,
    spatial_coordinates κ A, boost_preserves κ r, spatial_preserves κ A, ?_⟩
  rw [boost_pole, ← hx]
  refine Hyperbolic.ext rfl ?_
  change A (Real.sinh r • axis.val) = Real.sinh r • u.val
  rw [map_smul, hu]

private theorem preserves_trans {κ : ℝ} {e f : Hyperbolic κ ≃ Hyperbolic κ}
    (he : Spec.PreservesLorentz e) (hf : Spec.PreservesLorentz f) :
    Spec.PreservesLorentz (e.trans f) :=
  fun x y => (hf (e x) (e y)).trans (he x y)

private theorem preserves_symm {κ : ℝ} {e : Hyperbolic κ ≃ Hyperbolic κ}
    (he : Spec.PreservesLorentz e) : Spec.PreservesLorentz e.symm := by
  intro x y
  simpa only [Equiv.apply_symm_apply] using (he (e.symm x) (e.symm y)).symm

theorem transitive : Spec.transitive := by
  intro κ x y
  obtain ⟨_, _, bx, sx, _, _, _, hbx, hsx, hx⟩ := poleOrbit κ x
  obtain ⟨_, _, by', sy, _, _, _, hby, hsy, hy⟩ := poleOrbit κ y
  let ex := bx.trans sx
  let ey := by'.trans sy
  have hpx : ex (hyperbolicPole κ) = x := hx
  have hpy : ey (hyperbolicPole κ) = y := hy
  refine ⟨ex.symm.trans ey, preserves_trans (preserves_symm (preserves_trans hbx hsx))
    (preserves_trans hby hsy), ?_⟩
  change ey (ex.symm x) = y
  rw [← hpx, Equiv.symm_apply_apply, hpy]

private theorem lorentz_pole {κ : ℝ} (y : Hyperbolic κ) :
    KPlanes.Spec.lorentz κ (hyperbolicPole κ) y = y.time := by
  simp [KPlanes.Spec.lorentz, KPlanes.Spec.hyperbolicPole]

theorem oneLeLorentz : Spec.oneLeLorentz := by
  intro κ x y
  obtain ⟨e, he, hx⟩ := transitive κ x (hyperbolicPole κ)
  rw [← he x y, hx, lorentz_pole]
  exact one_le_time (e y)

theorem lorentzEqOne : Spec.lorentzEqOne := by
  intro κ x y
  obtain ⟨e, he, hx⟩ := transitive κ x (hyperbolicPole κ)
  rw [← he x y, hx, lorentz_pole, ← e.apply_eq_iff_eq, hx]
  constructor
  · intro h
    have hu := (e y).unit
    rw [h] at hu
    have hs : ‖(e y).space‖ ^ 2 = 0 := by linarith only [hu]
    have hv : ‖(e y).space‖ = 0 := sq_eq_zero_iff.mp hs
    exact (Hyperbolic.ext h (norm_eq_zero.mp hv)).symm
  · intro h
    rw [← h]
    rfl

end Geo05.KLorentz

import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelFunctions
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelIdentities
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarDensityComparison
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

noncomputable section

open Asymptotics Filter Set
open scoped Asymptotics ContDiff Topology

namespace Geo0701.ModelIdentities

open ModelFunctions

theorem contDiff_s (k : ℝ) : ContDiff ℝ ∞ (s k) := by
  change ContDiff ℝ ∞ (fun t => P202.ConstantCurvaturePolarData.s k t)
  by_cases hk : 0 < k
  · simp only [P202.ConstantCurvaturePolarData.s, ite_eq_left hk]
    fun_prop
  · by_cases hz : k = 0
    · simp only [P202.ConstantCurvaturePolarData.s, ite_eq_right hk, ite_eq_left hz]
      exact contDiff_id
    · simp only [P202.ConstantCurvaturePolarData.s, ite_eq_right hk, ite_eq_right hz]
      fun_prop

theorem s_zero (k : ℝ) : s k 0 = 0 :=
  (P202.Geometry.ConstantCurvaturePolar.scalar_model k).1

private theorem companion_zero (k : ℝ) : companion k 0 = 1 :=
  (P202.Geometry.ConstantCurvaturePolar.scalar_model k).2.1

theorem hasDerivAt_s (k t : ℝ) : HasDerivAt (s k) (companion k t) t :=
  (P202.Geometry.ConstantCurvaturePolar.scalar_model k).2.2.1 t

private theorem hasDerivAt_companion (k t : ℝ) :
    HasDerivAt (companion k) (-k * s k t) t :=
  (P202.Geometry.ConstantCurvaturePolar.scalar_model k).2.2.2.1 t

private theorem deriv_s_eq_companion (k : ℝ) : deriv (s k) = companion k :=
  funext fun t => (hasDerivAt_s k t).deriv

theorem deriv_s_zero (k : ℝ) : deriv (s k) 0 = 1 :=
  (P202.Geometry.ConstantCurvaturePolar.scalar_model k).2.2.2.2.2

theorem hasDerivAt_deriv_s (k t : ℝ) : HasDerivAt (deriv (s k)) (-k * s k t) t := by
  rw [deriv_s_eq_companion]
  exact hasDerivAt_companion k t

private theorem contDiff_companion (k : ℝ) : ContDiff ℝ ∞ (companion k) := by
  rw [← deriv_s_eq_companion]
  exact (contDiff_infty_iff_deriv.mp (contDiff_s k)).2

theorem s_energy (k t : ℝ) : deriv (s k) t ^ 2 + k * s k t ^ 2 = 1 := by
  let energy := fun x => companion k x ^ 2 + k * s k x ^ 2
  have h (x : ℝ) : HasDerivAt energy 0 x := by
    convert ((hasDerivAt_companion k x).pow 2).add
      (((hasDerivAt_s k x).pow 2).const_mul k) using 1
    ring
  rw [deriv_s_eq_companion]
  change energy t = 1
  rw [is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t 0]
  simp [energy, companion_zero, s_zero]

theorem s_pos {k t : ℝ} (ht : t ∈ comparisonInterval k) : 0 < s k t :=
  P202.Geometry.PolarDensityComparison.model_positive ht

theorem s_div_tendsto (k : ℝ) :
    Tendsto (fun t => s k t / t) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  P202.Geometry.PolarDensityComparison.model_normalization k

theorem contDiffOn_comparisonCotangent (k : ℝ) :
    ContDiffOn ℝ ∞ (comparisonCotangent k) (comparisonInterval k) :=
  (contDiff_companion k).contDiffOn.div (contDiff_s k).contDiffOn fun _ ht =>
    (s_pos ht).ne'

theorem hasDerivAt_comparisonCotangent {k t : ℝ} (ht : t ∈ comparisonInterval k) :
    HasDerivAt (comparisonCotangent k) (-(comparisonCotangent k t)^2 - k) t := by
  have hs := (s_pos ht).ne'
  change HasDerivAt (fun x => companion k x / s k x) (-(comparisonCotangent k t)^2 - k) t
  apply ((hasDerivAt_companion k t).div (hasDerivAt_s k t) hs).congr_deriv
  unfold comparisonCotangent
  field_simp
  ring

theorem hasDerivAt_comparisonCotangent_inv_sq {k t : ℝ} (ht : t ∈ comparisonInterval k) :
    HasDerivAt (comparisonCotangent k) (-1 / (s k t)^2) t := by
  have hs := (s_pos ht).ne'
  have h := s_energy k t
  rw [deriv_s_eq_companion] at h
  convert hasDerivAt_comparisonCotangent ht using 1
  unfold comparisonCotangent
  field_simp
  linarith only [h]

private theorem comparisonInterval_eq (k : ℝ) :
    comparisonInterval k = if 0 < k then Ioo 0 (Real.pi / Real.sqrt k) else Ioi 0 := by
  by_cases hk : 0 < k <;>
    ext t <;> simp [P202.PolarComparisonData.comparisonInterval, hk]

theorem strictAntiOn_comparisonCotangent (k : ℝ) :
    StrictAntiOn (comparisonCotangent k) (comparisonInterval k) := by
  have hconv : Convex ℝ (comparisonInterval k) := by
    rw [comparisonInterval_eq]
    split
    · exact convex_Ioo _ _
    · exact convex_Ioi _
  apply strictAntiOn_of_deriv_neg hconv (contDiffOn_comparisonCotangent k).continuousOn
  intro t ht
  have hmem := interior_subset ht
  rw [(hasDerivAt_comparisonCotangent_inv_sq hmem).deriv]
  exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (s_pos hmem))

/-- The numerator after subtracting the pole has vanishing Taylor coefficients
of orders zero, one, and two. -/
private theorem cotangent_numerator_isBigO (k : ℝ) :
    (fun t => t * companion k t - s k t) =O[𝓝 (0 : ℝ)] (fun t => t^3) := by
  let f := fun t => t * companion k t - s k t
  have hf : ContDiff ℝ 3 f :=
    ((contDiff_id.mul (contDiff_companion k)).sub (contDiff_s k)).of_le (by simp)
  have h₀ : f 0 = 0 := by simp [f, s_zero]
  have h₁ : deriv f = (fun t => -k * (t * s k t)) := by
    funext t
    have hd : HasDerivAt f _ t :=
      ((hasDerivAt_id t).mul (hasDerivAt_companion k t)).sub (hasDerivAt_s k t)
    apply (hd.congr_deriv ?_).deriv
    change 1 * companion k t + t * (-k * s k t) - companion k t = -k * (t * s k t)
    ring
  have h₂ : deriv (deriv f) 0 = 0 := by
    rw [h₁]
    simpa [s_zero, id] using
      (((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_s k 0)).const_mul (-k)).deriv
  let a := ((3 : ℝ) * (Nat.factorial 2 : ℝ))⁻¹ * iteratedDeriv 3 f 0
  have htaylor (t : ℝ) : taylorWithinEval f 3 univ 0 t = a * t^3 := by
    rw [taylorWithinEval_succ f 2, taylorWithinEval_succ f 1, taylorWithinEval_succ f 0]
    rw [taylor_within_zero_eval]
    have h₂' : iteratedDeriv 2 f 0 = 0 := by
      simpa only [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_zero] using h₂
    simp [a, h₀, iteratedDerivWithin_univ, h₂', h₁, smul_eq_mul]
    ring
  have hrem := (taylor_isLittleO_univ (x₀ := (0 : ℝ)) hf).isBigO
  simp only [htaylor, sub_zero] at hrem
  exact (hrem.add (isBigO_const_mul_self a (fun t : ℝ => t^3) (𝓝 0))).congr_left
    fun t => sub_add_cancel (f t) (a * t^3)

theorem comparisonCotangent_sub_inv_isBigO (k : ℝ) :
    (fun t => comparisonCotangent k t - 1 / t) =O[𝓝[>] (0 : ℝ)] (fun t => t) := by
  let l := 𝓝[>] (0 : ℝ)
  have hi : ∀ᶠ t in l, t ∈ comparisonInterval k :=
    P202.Geometry.PolarDensityComparison.comparisonInterval_eventually k
  have ht : ∀ᶠ t in l, t ≠ 0 := hi.mono fun t h => (mem_comparisonInterval k t).1 h |>.1.ne'
  have hinv : Tendsto (fun t => t / s k t) l (𝓝 1) := by
    simpa only [inv_div, inv_one] using (s_div_tendsto k).inv₀ one_ne_zero
  have hbounded := hinv.isBigO_one ℝ
  have hnum : (fun t => t * companion k t - s k t) =O[l] (fun t => t^3) :=
    (cotangent_numerator_isBigO k).mono nhdsWithin_le_nhds
  have hscaled : (fun t => (t * companion k t - s k t) / t^2) =O[l] (fun t => t) := by
    refine (hnum.mul (isBigO_refl (fun t : ℝ => (t^2)⁻¹) l)).congr' ?_ ?_
    · exact Eventually.of_forall fun t => (div_eq_mul_inv _ _).symm
    · filter_upwards [ht] with t ht
      field_simp
  refine (hscaled.mul hbounded).congr' ?_ (Eventually.of_forall fun t => mul_one t)
  filter_upwards [hi, ht] with t hi ht
  have hs := (s_pos hi).ne'
  unfold comparisonCotangent
  field_simp

theorem comparisonCotangent_reflect {k t : ℝ} (hk : 0 < k)
    (_ht : t ∈ comparisonInterval k) :
    comparisonCotangent k ((b k).toReal - t) = -comparisonCotangent k t := by
  have hs := (Real.sqrt_pos.2 hk).ne'
  have hrad : (b k).toReal = Real.pi / Real.sqrt k := by
    simp [P202.PolarIntegrationData.rho, hk, (div_pos Real.pi_pos (Real.sqrt_pos.2 hk)).le]
  have hang : Real.sqrt k * ((b k).toReal - t) = Real.pi - Real.sqrt k * t := by
    rw [hrad, mul_sub, ← mul_div_assoc, mul_comm (Real.sqrt k) Real.pi,
      mul_div_cancel_right₀ _ hs]
  simp [comparisonCotangent, P202.ConstantCurvaturePolarData.s,
    P202.ConstantCurvaturePolarData.c, hk, hang, Real.sin_pi_sub, Real.cos_pi_sub, neg_div]

theorem m_zero (k : ℝ) : m k 0 = 0 := by
  simp [m]

theorem hasDerivAt_m (k t : ℝ) : HasDerivAt (m k) (s k t) t := by
  have hc := (contDiff_s k).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem deriv_m_eq_s (k : ℝ) : deriv (m k) = s k :=
  funext fun t => (hasDerivAt_m k t).deriv

theorem contDiff_m (k : ℝ) : ContDiff ℝ ∞ (m k) := by
  apply contDiff_infty_iff_deriv.mpr
  rw [deriv_m_eq_s]
  exact ⟨fun t => (hasDerivAt_m k t).differentiableAt, contDiff_s k⟩

private theorem s_neg (k t : ℝ) : s k (-t) = -s k t := by
  by_cases hk : 0 < k
  · simp [P202.ConstantCurvaturePolarData.s, hk, Real.sin_neg, neg_div]
  · by_cases hz : k = 0 <;>
      simp [P202.ConstantCurvaturePolarData.s, hk, hz, Real.sinh_neg, neg_div]

theorem even_m (k : ℝ) : Function.Even (m k) := by
  intro t
  unfold m
  rw [intervalIntegral.integral_symm (-t) 0]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := t) (s k)
  rw [neg_zero] at h
  rw [← h]
  simp [s_neg, intervalIntegral.integral_neg]

theorem hasDerivAt_deriv_m (k t : ℝ) : HasDerivAt (deriv (m k)) (deriv (s k) t) t := by
  rw [deriv_m_eq_s, deriv_s_eq_companion]
  exact hasDerivAt_s k t

theorem hasDerivAt_deriv_m_one_sub (k t : ℝ) :
    HasDerivAt (deriv (m k)) (1 - k * m k t) t := by
  have hc := (contDiff_s k).continuous.const_mul (-k)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := t) (fun x _ => hasDerivAt_companion k x) (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul, companion_zero] at h
  have heq : deriv (s k) t = 1 - k * m k t := by
    rw [deriv_s_eq_companion, m]
    linarith only [h]
  rw [← heq]
  exact hasDerivAt_deriv_m k t

theorem strictMonoOn_m (k : ℝ) :
    StrictMonoOn (m k) {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < b k} := by
  have hset : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < b k} =
      if 0 < k then Ico 0 (Real.pi / Real.sqrt k) else Ici 0 := by
    by_cases hk : 0 < k
    · have hr := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
      ext t
      simp [P202.PolarIntegrationData.rho, hk, ENNReal.ofReal_lt_ofReal_iff hr]
    · ext t
      simp [P202.PolarIntegrationData.rho, hk]
  rw [hset]
  apply strictMonoOn_of_deriv_pos
  · split
    · exact convex_Ico _ _
    · exact convex_Ici _
  · exact (contDiff_m k).continuous.continuousOn
  · intro t ht
    rw [deriv_m_eq_s]
    apply s_pos
    rw [comparisonInterval_eq]
    by_cases hk : 0 < k
    · simpa [hk, interior_Ico] using ht
    · simpa [hk, interior_Ici] using ht

end Geo0701.ModelIdentities

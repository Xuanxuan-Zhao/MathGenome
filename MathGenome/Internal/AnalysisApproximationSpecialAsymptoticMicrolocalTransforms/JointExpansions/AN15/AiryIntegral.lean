import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology
namespace JointExpansions.AN15.Airy

private lemma ray_properties {u : ℂ} (hu : u = uPlus ∨ u = uMinus) :
    u ^ 3 = -1 ∧ ‖u‖ = 1 := by
  have hp : uPlus ^ 3 = -1 := by
    unfold uPlus
    rw [← exp_nat_mul, show (↑(3 : ℕ) : ℂ) * (I * Real.pi / 3) = Real.pi * I by
      push_cast; ring, exp_pi_mul_I]
  have hn : ‖uPlus‖ = 1 := by
    unfold uPlus
    rw [norm_exp, show I * (Real.pi : ℂ) / 3 = ((Real.pi / 3 : ℝ) : ℂ) * I by
      push_cast; ring]
    simp
  rcases hu with rfl | rfl
  · exact ⟨hp, hn⟩
  · have hm : uMinus = uPlus⁻¹ := by simp [uMinus, uPlus, neg_div, exp_neg]
    rw [hm, inv_pow, hp, norm_inv, hn]
    simp

private def majorant (M : ℝ) (k : ℕ) (r : ℝ) :=
  Real.exp (1 + (M + 1)^2) * (r ^ k * Real.exp (-r))

private lemma majorant_int (M : ℝ) (k : ℕ) :
    IntegrableOn (majorant M k) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_rpow (s := (k : ℝ)) (p := 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
  simp only [Real.rpow_natCast, Real.rpow_one] at h
  exact h.const_mul _

private lemma ray_bound {u : ℂ} (hu : u = uPlus ∨ u = uMinus)
    (k : ℕ) {z : ℂ} {M r : ℝ} (hz : ‖z‖ ≤ M) (hr : 0 ≤ r) :
    ‖rayMoment u k z r‖ ≤ majorant M k r := by
  obtain ⟨hc, hn⟩ := ray_properties hu
  have ht : ‖(r : ℂ) * u‖ = r := by simp [hn, abs_of_nonneg hr]
  have he : (((r : ℂ) * u)^3 / 3).re = -(r^3 / 3) := by
    rw [mul_pow, hc, show (r : ℂ)^3 * (-1) / 3 = ((-(r^3 / 3) : ℝ) : ℂ) by
      push_cast; ring, ofReal_re]
  have hl := neg_le_abs (z * (r * u)).re
  have hb : |(z * (r * u)).re| ≤ M * r := (abs_re_le_norm (z * (r * u))).trans (by
    rw [norm_mul, ht]; exact mul_le_mul_of_nonneg_right hz hr)
  unfold rayMoment kernel majorant
  rw [norm_mul, norm_mul, hn, norm_pow, norm_neg, ht, one_mul, norm_exp, sub_re, he,
    mul_left_comm (Real.exp _) (r ^ k), ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr k)
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (r - 2 * (M + 1)), mul_nonneg hr (sq_nonneg (r - 1)),
    sq_nonneg (2 * r - 1)]

theorem rayMoment_integrable (u : ℂ) (hu : u = uPlus ∨ u = uMinus) (k : ℕ) (z : ℂ) :
    IntegrableOn (rayMoment u k z) (Ioi 0) := by
  refine (majorant_int ‖z‖ k).mono' ?_ ?_
  · exact (show Continuous (rayMoment u k z) by unfold rayMoment kernel; fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact ray_bound hu k le_rfl (le_of_lt hr)


private lemma moment_deriv (u : ℂ) (k : ℕ) (r : ℝ) (z : ℂ) :
    HasDerivAt (fun w => rayMoment u k w r) (rayMoment u (k+1) z r) z := by
  let t := (r : ℂ) * u
  have hd := (((hasDerivAt_id' z).mul_const t).const_sub (t^3 / 3)).cexp.const_mul
    (u * (-t)^k)
  rw [show rayMoment u (k+1) z r = u * (-t)^k * (exp (t^3/3 - z*t) * -(1*t)) by
    unfold rayMoment kernel
    rw [pow_succ]
    dsimp [t]
    ring]
  exact hd

private def rayIntegral (u : ℂ) (k : ℕ) (z : ℂ) :=
  ∫ r : ℝ in Ioi 0, rayMoment u k z r

private lemma ray_deriv {u : ℂ} (hu : u = uPlus ∨ u = uMinus) (k : ℕ) (z : ℂ) :
    HasDerivAt (rayIntegral u k) (rayIntegral u (k+1) z) z := by
  have hi := rayMoment_integrable u hu
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := rayMoment u k) (F' := rayMoment u (k+1))
    (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w => (hi k w).aestronglyMeasurable)
    (hi k z) (hi (k+1) z).aestronglyMeasurable ?_
    (majorant_int (‖z‖ + 1) (k+1)) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr w hw
    refine ray_bound hu _ ?_ (le_of_lt hr)
    have hd := Metric.mem_ball.mp hw
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le w z]
  · exact Eventually.of_forall fun r w _ => moment_deriv u k r w

private lemma contour_eq (k : ℕ) :
    contourMoment k = fun z =>
      (rayIntegral uPlus k z - rayIntegral uMinus k z) / (2 * Real.pi * I) := by
  funext z
  unfold contourMoment rayIntegral
  rw [integral_sub (rayMoment_integrable _ (.inl rfl) k z)
    (rayMoment_integrable _ (.inr rfl) k z)]

theorem contourMoment_deriv (k : ℕ) (z : ℂ) :
    HasDerivAt (contourMoment k) (contourMoment (k+1) z) z := by
  rw [contour_eq, contour_eq]
  exact ((ray_deriv (.inl rfl) k z).sub (ray_deriv (.inr rfl) k z)).div_const _

theorem contourMoment_zero : contourMoment 0 = Ai := by
  funext z
  simp [contourMoment, Ai, rayMoment]

theorem differentiable_Ai : Differentiable ℂ Ai := by
  rw [← contourMoment_zero]
  exact fun z => (contourMoment_deriv 0 z).differentiableAt

theorem iteratedDeriv_Ai (k : ℕ) (z : ℂ) : iteratedDeriv k Ai z = contourMoment k z := by
  induction k generalizing z with
  | zero => simp [contourMoment_zero]
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (contourMoment_deriv k z).deriv


private lemma kernel_limit {u : ℂ} (hu : u = uPlus ∨ u = uMinus) (z : ℂ) :
    Tendsto (fun r : ℝ => kernel (r * u) z) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (g := majorant ‖z‖ 0) ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    simpa only [rayMoment, pow_zero, mul_one, norm_mul, (ray_properties hu).2, one_mul]
      using ray_bound hu 0 (le_refl ‖z‖) hr
  · unfold majorant
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
      (Real.exp (1 + (‖z‖ + 1)^2))

private lemma radial_deriv (u z : ℂ) (r : ℝ) :
    HasDerivAt (fun x : ℝ => kernel (x * u) z)
      (rayMoment u 2 z r - z * rayMoment u 0 z r) r := by
  have ht : HasDerivAt (fun x : ℝ => (x : ℂ) * u) u r := by
    simpa using (ofRealCLM.hasDerivAt (x := r)).mul_const u
  have hd := (((ht.pow 3).div_const 3).sub (ht.const_mul z)).cexp
  unfold kernel rayMoment
  unfold kernel
  convert hd using 1
  norm_num
  ring

private lemma ray_boundary {u : ℂ} (hu : u = uPlus ∨ u = uMinus) (z : ℂ) :
    rayIntegral u 2 z - z * rayIntegral u 0 z = -1 := by
  have hi := rayMoment_integrable u hu 2 z
  have hj := (rayMoment_integrable u hu 0 z).const_mul z
  have he := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (fun r _ => radial_deriv u z r) (hi.sub hj) (kernel_limit hu z)
  rw [integral_sub hi hj, integral_const_mul] at he
  simpa [rayIntegral, kernel] using he

theorem Ai_ode (z : ℂ) : deriv (deriv Ai) z = z * Ai z := by
  have h := iteratedDeriv_Ai 2 z
  rw [show 2 = 0 + 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_zero] at h
  rw [h, ← contourMoment_zero, contour_eq, contour_eq]
  have hp := ray_boundary (u := uPlus) (.inl rfl) z
  have hm := ray_boundary (u := uMinus) (.inr rfl) z
  change (rayIntegral uPlus 2 z - rayIntegral uMinus 2 z) / _ = _
  rw [sub_eq_iff_eq_add.mp hp, sub_eq_iff_eq_add.mp hm]
  ring

end JointExpansions.AN15.Airy

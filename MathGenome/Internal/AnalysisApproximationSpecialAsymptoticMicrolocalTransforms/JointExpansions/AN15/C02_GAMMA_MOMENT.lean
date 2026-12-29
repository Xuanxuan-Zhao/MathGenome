import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C02_GAMMA_MOMENT
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

open MeasureTheory Set Filter Topology Complex
namespace JointExpansions.AN15

theorem gammaIntegral : Specs.JointExpansions.AN15.gammaIntegral :=
  fun _ h => ⟨Real.GammaIntegral_convergent h, Real.Gamma_eq_integral h⟩

theorem gammaFactorial : Specs.JointExpansions.AN15.gammaFactorial :=
  Real.Gamma_nat_eq_factorial

private noncomputable def kernel (β : ℝ) (z : ℂ) (t : ℝ) :=
  exp (-(z * t)) * ↑(t ^ (β - 1))

private lemma norm_kernel (β : ℝ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖kernel β z t‖ = t ^ (β - 1) * Real.exp (-z.re * t) := by
  simp [kernel, norm_exp, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht (β - 1)),
    mul_comm]

private lemma majorant {s c : ℝ} (hs : -1 < s) (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ s * Real.exp (-c * t)) (Ioi 0) := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow hs (show (0 : ℝ) < 1 by norm_num) hc

private lemma convergence {β : ℝ} (hb : 0 < β) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (kernel β z) (Ioi 0) := by
  refine Integrable.mono' (majorant (show -1 < β - 1 by linarith) hz) ?_ ?_
  · unfold kernel
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (norm_kernel β z ht).le

private noncomputable def moment (β : ℝ) (z : ℂ) := ∫ t in Ioi 0, kernel β z t

private lemma diffMoment {β : ℝ} (hb : 0 < β) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (moment β) z := by
  have hs : {w : ℂ | z.re / 2 < w.re} ∈ 𝓝 z :=
    continuous_re.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hz))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel β) (F' := fun w t => kernel β w t * (-↑t)) hs
    (by exact Eventually.of_forall fun w => by unfold kernel; fun_prop)
    (convergence hb hz) (by unfold kernel; fun_prop)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      intro w hw
      change 0 < t at ht
      change z.re / 2 < w.re at hw
      rw [norm_mul, norm_kernel β w ht, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ht, Real.rpow_sub_one ht.ne', mul_right_comm, div_mul_cancel₀ _ ht.ne']
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hw.le) ht.le)) (Real.rpow_nonneg ht.le _))
    (majorant (show -1 < β by linarith) (half_pos hz))
    (by
      refine Eventually.of_forall fun t w _ => ?_
      unfold kernel
      convert ((((hasDerivAt_id' w).mul_const (t : ℂ)).neg).cexp.mul_const
        ((t ^ (β - 1) : ℝ) : ℂ)) using 1
      simp only [Pi.neg_apply]
      ring)
  exact h.2.differentiableAt

private lemma momentReal {β r : ℝ} (hb : 0 < β) (hr : 0 < r) :
    moment β r = ↑(Real.Gamma β) * exp (-(β : ℂ) * log r) := by
  calc
    _ = ↑(∫ t : ℝ in Ioi 0, t ^ (β - 1) * Real.exp (-(r * t))) := by
      rw [← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by simp [kernel, mul_comm]
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hb hr, Real.rpow_def_of_pos (by positivity),
        one_div, Real.log_inv, ofReal_mul, ofReal_exp, ofReal_mul, ofReal_neg, ofReal_log hr.le]
      rw [mul_comm, neg_mul, neg_mul, mul_comm (log ↑r)]

theorem laplaceGammaMoment : Specs.JointExpansions.AN15.laplaceGammaMoment := by
  intro β hb z hz
  refine ⟨by rw [log_im]; exact abs_arg_lt_pi_div_two_iff.mpr (.inl hz), convergence hb hz, ?_⟩
  let U := {w : ℂ | 0 < w.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_gt reLm.isLinear 0).isPreconnected
  have hJ : AnalyticOnNhd ℂ (moment β) U :=
    DifferentiableOn.analyticOnNhd (fun w hw => (diffMoment hb hw).differentiableWithinAt) ho
  have hG : AnalyticOnNhd ℂ (fun w => ↑(Real.Gamma β) * exp (-(β : ℂ) * log w)) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro w hw
    exact ((differentiableAt_log (.inl hw)).const_mul (-(β : ℂ)) |>.cexp
      |>.const_mul (Real.Gamma β : ℂ)).differentiableWithinAt
  have ht : Tendsto ofReal (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ofReal_ne_one.mpr (ne_of_gt hr)
  refine hJ.eqOn_of_preconnected_of_frequently_eq hG hc
    (show (1 : ℂ) ∈ U by simp [U]) (ht.frequently ?_) hz
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact momentReal hb (lt_trans zero_lt_one hr)

end JointExpansions.AN15

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_GAMMA
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_GAMMA_MOMENT
import Mathlib.Analysis.MellinTransform

open MeasureTheory Set Filter Topology Complex Asymptotics
namespace JointExpansions.AN14

theorem complexLaplaceMoment (z a : ℂ) (hz : 0 < z.re) (ha : 0 < a.re) (n : ℕ) :
    IntegrableOn (fun t : ℝ => exp (-(z * t)) * (t : ℂ) ^ (a + n - 1)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, exp (-(z * t)) * (t : ℂ) ^ (a + n - 1)) =
      Gamma (a + n) * z ^ (-a - n) := by
  let f : ℝ → ℂ := fun t => exp (-(z * t))
  have hf : LocallyIntegrableOn f (Ioi 0) :=
    (show Continuous f by unfold f; fun_prop).continuousOn.locallyIntegrableOn measurableSet_Ioi
  have hn (t : ℝ) : ‖f t‖ = Real.exp (-z.re * t) := by simp [f, norm_exp]
  have ht : f =O[atTop] (fun t => Real.exp (-z.re * t)) := by
    apply isBigO_of_le
    intro t
    rw [hn, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hb : f =O[𝓝[>] (0 : ℝ)] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    apply IsBigO.of_bound'
    filter_upwards [self_mem_nhdsWithin] with t h
    change 0 < t at h
    simp only [hn, neg_zero, Real.rpow_zero, norm_one]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) h.le)
  have hs : 0 < (a + n).re := by simp only [add_re, natCast_re]; positivity
  constructor
  · simpa only [MellinConvergent, smul_eq_mul, f, mul_comm] using
      mellinConvergent_of_isBigO_rpow_exp hz hf ht hb hs
  let U := {s : ℂ | 0 < s.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hc : IsPreconnected U := (convex_halfSpace_gt reLm.isLinear 0).isPreconnected
  have hM : AnalyticOnNhd ℂ (mellin f) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro s h
    exact (mellin_differentiableAt_of_isBigO_rpow_exp hz hf ht hb h).differentiableWithinAt
  have hG : AnalyticOnNhd ℂ (fun s => Gamma s * exp (-s * log z)) U := by
    intro s h
    exact (Gamma_halfPlane s h).2.1.mul ((analyticAt_id.neg.mul analyticAt_const).cexp)
  have hlim : Tendsto ofReal (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 1))
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact ofReal_ne_one.mpr (ne_of_gt hr)
  have heq : EqOn (mellin f) (fun s => Gamma s * exp (-s * log z)) U := by
    refine hM.eqOn_of_preconnected_of_frequently_eq hG hc
      (show (1 : ℂ) ∈ U by simp [U]) (hlim.frequently ?_)
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with r hr
    change mellin f r = Gamma ↑r * exp (-↑r * log z)
    rw [Gamma_ofReal, ← (AN15.laplaceGammaMoment r (lt_trans zero_lt_one hr) z hz).2.2]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht'
    simp only [f, smul_eq_mul, ofReal_cpow (le_of_lt ht'), ofReal_sub, ofReal_one, mul_comm]
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  rw [cpow_def_of_ne_zero hz0, ← neg_add', mul_comm (log z)]
  simpa only [mellin, smul_eq_mul, f, mul_comm] using heq (show a + n ∈ U from hs)

end JointExpansions.AN14

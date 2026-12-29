import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GammaMoments
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.HalfPlane

open Filter MeasureTheory Set Asymptotics
open scoped Topology
namespace JointExpansions.AN14

private noncomputable def weight (k : ℕ) (t : ℝ) : ℂ :=
  (Real.log t : ℂ) ^ k * (Real.exp (-t) : ℂ)

private lemma weight_succ (k : ℕ) :
    weight (k+1) = fun t => Real.log t • weight k t := by
  funext t
  simp only [weight, pow_succ', mul_assoc, Complex.real_smul]

-- Each logarithm costs an arbitrarily small amount of decay at either end.
private lemma bounds (k : ℕ) (x : ℝ) (hx : 0 < x) :
    LocallyIntegrableOn (weight k) (Ioi 0) ∧
    ∃ a b : ℝ, x < a ∧ b < x ∧ weight k =O[atTop] (· ^ (-a)) ∧
      weight k =O[𝓝[>] 0] (· ^ (-b)) := by
  induction k with
  | zero =>
    simp only [show weight 0 = fun t => (Real.exp (-t) : ℂ) by funext t; simp [weight]]
    have hc := Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_neg (G := ℝ)))
    refine ⟨hc.continuousOn.locallyIntegrableOn measurableSet_Ioi, x+1, 0, lt_add_one _, hx, ?_, ?_⟩
    · rw [← isBigO_norm_left]
      simp_rw [Complex.norm_real, isBigO_norm_left]
      simpa only [neg_one_mul] using (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-(x+1))).isBigO
    · simp_rw [neg_zero, Real.rpow_zero]
      refine isBigO_const_of_tendsto (?_ : Tendsto _ _ (𝓝 (1 : ℂ))) one_ne_zero
      rw [(by simp : (1 : ℂ) = Real.exp (-0))]
      exact hc.continuousWithinAt
  | succ k ih =>
    obtain ⟨hc, a, b, ha, hb, ht, hz⟩ := ih
    obtain ⟨u, hu, hua⟩ := exists_between ha
    obtain ⟨v, hbv, hv⟩ := exists_between hb
    rw [weight_succ]
    exact ⟨hc.continuousOn_smul isOpen_Ioi.isLocallyClosed
      (Real.continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi)),
      u, v, hu, hv, isBigO_rpow_top_log_smul hua ht, isBigO_rpow_zero_log_smul hbv hz⟩

theorem gammaMoment_integrable (k : ℕ) (z : ℂ) (hz : 0 < z.re) :
    IntegrableOn (gammaMoment k z) (Ioi 0) := by
  obtain ⟨hc, a, b, ha, hb, ht, h0⟩ := bounds k z.re hz
  exact mellinConvergent_of_isBigO_rpow hc ht ha h0 hb

theorem iteratedDeriv_Gamma_eq_integral (k : ℕ) (z : ℂ) (hz : 0 < z.re) :
    iteratedDeriv k Complex.Gamma z = ∫ t in Ioi (0 : ℝ), gammaMoment k z t := by
  change iteratedDeriv k Complex.Gamma z = mellin (weight k) z
  induction k generalizing z with
  | zero =>
    rw [iteratedDeriv_zero, Complex.Gamma_eq_integral hz]
    simp only [Complex.GammaIntegral, mellin, weight, pow_zero, one_mul, smul_eq_mul, mul_comm]
  | succ k ih =>
    obtain ⟨hc, a, b, ha, hb, ht, h0⟩ := bounds k z.re hz
    rw [iteratedDeriv_succ, weight_succ]
    apply HasDerivAt.deriv
    apply (mellin_hasDerivAt_of_isBigO_rpow hc ht ha h0 hb).2.congr_of_eventuallyEq
    filter_upwards [(Complex.isOpen_re_gt 0).mem_nhds hz] with w hw using ih w hw

theorem gammaMoment_majorant (k : ℕ) (d D : ℝ) (hd : 0 < d) (hdD : d ≤ D) :
    ∃ g : ℝ → ℝ, IntegrableOn g (Ioi 0) ∧
      ∀ z : ℂ, d ≤ z.re → z.re ≤ D → ∀ t : ℝ, 0 < t → ‖gammaMoment k z t‖ ≤ g t := by
  refine ⟨fun t => ‖gammaMoment k d t‖ + ‖gammaMoment k D t‖,
    Integrable.add (gammaMoment_integrable k d hd).norm
      (gammaMoment_integrable k D (hd.trans_le hdD)).norm, ?_⟩
  intro z hl hu t ht
  have h (w : ℂ) : ‖gammaMoment k w t‖ = t ^ (w.re - 1) * ‖weight k t‖ := by
    rw [gammaMoment, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht,
      Complex.sub_re, Complex.one_re]
    rfl
  rcases le_total t 1 with ht1 | ht1
  · refine le_add_of_le_of_nonneg ?_ (norm_nonneg _)
    rw [h, h, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge ht ht1 (sub_le_sub hl le_rfl)) (norm_nonneg _)
  · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
    rw [h, h, Complex.ofReal_re]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le ht1 (sub_le_sub hu le_rfl)) (norm_nonneg _)

end JointExpansions.AN14

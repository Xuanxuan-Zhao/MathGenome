import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EulerCompact
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_GAMMA

open Filter MeasureTheory Set Complex
open scoped Topology
namespace JointExpansions.AN14

-- Normalize the truncated Euler kernel by the exponential in the Gamma integral.
private noncomputable def ratio (n : ℕ) : ℝ → ℝ :=
  (Ioc 0 (n : ℝ)).indicator fun t => (1 - t / n) ^ n / Real.exp (-t)

private lemma ratio_meas (n : ℕ) : Measurable (ratio n) := by
  unfold ratio
  apply Measurable.indicator _ measurableSet_Ioc
  fun_prop

private lemma ratio_bounds (n : ℕ) (t : ℝ) : ratio n t ∈ Icc (0 : ℝ) 1 := by
  unfold ratio
  by_cases ht : t ∈ Ioc 0 (n : ℝ)
  · rw [indicator_of_mem ht]
    exact ⟨div_nonneg (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ ht.2
      (Nat.cast_nonneg n))) _) (Real.exp_pos _).le,
      (div_le_one (Real.exp_pos _)).mpr (Real.one_sub_div_pow_le_exp_neg ht.2)⟩
  · simp [indicator_of_notMem ht]

private lemma ratio_limit (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n => ratio n t) atTop (𝓝 1) := by
  have h := (Real.tendsto_one_add_div_pow_exp (-t)).div_const (Real.exp (-t))
  rw [div_self (Real.exp_pos _).ne'] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop ⌈t⌉₊] with n hn
  simp [ratio, indicator_of_mem (show t ∈ Ioc 0 (n : ℝ) from ⟨ht, Nat.ceil_le.mp hn⟩),
    neg_div, sub_eq_add_neg]

private lemma ratio_integral {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    GammaSeq z n = ∫ t in Ioi (0 : ℝ), ratio n t • gammaMoment 0 z t := by
  rw [GammaSeq_eq_approx_Gamma_integral hz hn,
    intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
  have he : (fun t => ratio n t • gammaMoment 0 z t) =
      (Ioc 0 (n : ℝ)).indicator
        (fun t => (((1 - t / n) ^ n : ℝ) : ℂ) * (t : ℂ) ^ (z - 1)) := by
    funext t
    unfold ratio
    by_cases ht : t ∈ Ioc 0 (n : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, gammaMoment, pow_zero, one_mul,
        real_smul, ofReal_div, mul_comm ((t : ℂ) ^ (z - 1)), ← mul_assoc,
        div_mul_cancel₀ _ (ofReal_ne_zero.mpr (Real.exp_pos _).ne')]
    · simp [indicator_of_notMem ht]
  rw [he, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

private lemma ratio_error (g : ℝ → ℝ) (hg : IntegrableOn g (Ioi 0)) :
    (∀ n, IntegrableOn (fun t => ‖1 - ratio n t‖ * g t) (Ioi 0)) ∧
    Tendsto (fun n => ∫ t in Ioi (0 : ℝ), ‖1 - ratio n t‖ * g t) atTop (𝓝 0) := by
  have hm (n : ℕ) : Measurable (fun t => ‖1 - ratio n t‖) :=
    (measurable_const.sub (ratio_meas n)).norm
  have hb (n : ℕ) (t : ℝ) : ‖1 - ratio n t‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (ratio_bounds n t).2)]
    exact sub_le_self _ (ratio_bounds n t).1
  have hi (n : ℕ) : IntegrableOn (fun t => ‖1 - ratio n t‖ * g t) (Ioi 0) := by
    exact Integrable.bdd_smul hg 1 (hm n).aestronglyMeasurable
      (ae_of_all _ fun t => by rw [norm_norm]; exact hb n t)
  refine ⟨hi, ?_⟩
  conv_rhs => rw [← integral_zero (μ := volume.restrict (Ioi (0 : ℝ))) (G := ℝ)]
  apply tendsto_integral_of_dominated_convergence (fun t => ‖g t‖) (fun n => (hi n).1)
    (Integrable.norm hg)
  · intro n
    filter_upwards with t
    rw [norm_mul, norm_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n t)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (ratio_limit t ht)).norm.mul_const (g t)

theorem GammaSeq_uniformOn_compact (K : Set ℂ) (hK : IsCompact K)
    (hpos : K ⊆ {z : ℂ | 0 < z.re}) :
    TendstoUniformlyOn (fun n z => GammaSeq z n) Gamma atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨a, ha, hlo⟩ := hK.exists_isMinOn hne continuous_re.continuousOn
  obtain ⟨b, hb, hhi⟩ := hK.exists_isMaxOn hne continuous_re.continuousOn
  obtain ⟨g, hg, hbound⟩ := gammaMoment_majorant 0 a.re b.re (hpos ha) (hlo hb)
  obtain ⟨hi, ht⟩ := ratio_error g hg
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_ne_atTop 0] with n hn hn0
  intro z hz
  have hm := gammaMoment_integrable 0 z (hpos hz)
  have hr : IntegrableOn (fun t => ratio n t • gammaMoment 0 z t) (Ioi 0) := by
    exact Integrable.bdd_smul hm 1 (ratio_meas n).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (ratio_bounds n t).1]
        exact (ratio_bounds n t).2)
  have he := iteratedDeriv_Gamma_eq_integral 0 z (hpos hz)
  rw [iteratedDeriv_zero] at he
  rw [dist_eq_norm, he, ratio_integral (hpos hz) hn0, ← integral_sub hm hr]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hi n) ?_) hn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
  rw [show gammaMoment 0 z t - ratio n t • gammaMoment 0 z t =
    (1 - ratio n t) • gammaMoment 0 z t by rw [sub_smul, one_smul], norm_smul]
  exact mul_le_mul_of_nonneg_left (hbound z (hlo hz) (hhi hz) t ht') (norm_nonneg _)

end JointExpansions.AN14

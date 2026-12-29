import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GammaCut
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_GAMMA

open Filter MeasureTheory Set Complex Asymptotics
open scoped Topology
namespace JointExpansions.AN14

private noncomputable def cutWeight (x : ℝ) : ℝ → ℂ :=
  (Ioi x).indicator (fun t => (Real.exp (-t) : ℂ))

private lemma cutMellin (a : ℂ) (x : ℝ) (hx : 0 < x) :
    MellinConvergent (cutWeight x) a ∧ DifferentiableAt ℂ (mellin (cutWeight x)) a := by
  have hc : LocallyIntegrableOn (cutWeight x) (Ioi 0) :=
    ((show Continuous (fun t : ℝ => (Real.exp (-t) : ℂ)) by fun_prop).locallyIntegrable.indicator
      measurableSet_Ioi).locallyIntegrableOn _
  have ht : cutWeight x =O[atTop] fun t => Real.exp (-1 * t) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop x] with t h
    simp [cutWeight, h, Complex.norm_exp]
  have hb : cutWeight x =O[𝓝[>] 0] fun t : ℝ => t ^ (-(a.re - 1)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)] with t h
    simp [cutWeight, not_lt.mpr (le_of_lt (show t < x from h))]
  exact ⟨mellinConvergent_of_isBigO_rpow_exp zero_lt_one hc ht hb (sub_one_lt _),
    mellin_differentiableAt_of_isBigO_rpow_exp zero_lt_one hc ht hb (sub_one_lt _)⟩

theorem upperGamma_integrable (a : ℂ) (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1)) (Ioi x) := by
  have h := (cutMellin a x hx).1
  simp_rw [MellinConvergent, cutWeight, ← indicator_smul, IntegrableOn,
    integrable_indicator_iff measurableSet_Ioi, IntegrableOn, smul_eq_mul,
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hx.le)] at h
  simpa only [IntegrableOn, mul_comm] using h


theorem upperGamma_entire (x : ℝ) (hx : 0 < x) :
    Differentiable ℂ (fun a => upperGamma a x) := by
  have he : (fun a => upperGamma a x) = mellin (cutWeight x) := by
    funext a
    simp_rw [upperGamma, mellin, cutWeight, ← indicator_smul, smul_eq_mul,
      integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset
        (Ioi_subset_Ioi hx.le)]
    simp only [mul_comm]
  rw [he]
  exact fun a => (cutMellin a x hx).2

theorem partialGamma_add_upperGamma (a : ℂ) (x : ℝ) (hx : 0 < x) (ha : 0 < a.re) :
    IntervalIntegrable (fun t : ℝ => (Real.exp (-t) : ℂ) * (t : ℂ) ^ (a - 1)) volume 0 x ∧
    partialGamma a x + upperGamma a x = Gamma a := by
  have hi := (GammaIntegral_convergent ha).mono_set (show Ioc 0 x ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mpr hi, ?_⟩
  rw [partialGamma, intervalIntegral.integral_of_le hx.le, upperGamma,
    ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi (upperGamma_integrable a x hx),
    Ioc_union_Ioi_eq_Ioi hx.le, Gamma_eq_integral ha, GammaIntegral]

theorem lowerGamma_add_one (a : ℂ) (x : ℝ) (hx : 0 < x) (ha : 0 < a.re) :
    partialGamma (a + 1) x = a * partialGamma a x - Real.exp (-x) * (x : ℂ) ^ a :=
  partialGamma_add_one ha hx.le

theorem upperGamma_add_one (a : ℂ) (x : ℝ) (hx : 0 < x) :
    upperGamma (a + 1) x = a * upperGamma a x + Real.exp (-x) * (x : ℂ) ^ a := by
  have h := upperGamma_entire x hx
  have hl : Differentiable ℂ (fun z => upperGamma (z + 1) x) :=
    h.comp (differentiable_id.add_const 1)
  have hr : Differentiable ℂ (fun z => z * upperGamma z x + Real.exp (-x) * (x : ℂ) ^ z) :=
    (differentiable_id.mul h).add ((differentiable_const _).mul
      (differentiable_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))))
  refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hl.analyticAt z)
    (fun z _ => hr.analyticAt z) (z₀ := 1) ?_) a
  filter_upwards [(isOpen_re_gt 0).mem_nhds (show 0 < (1 : ℂ).re by simp)] with z hz
  have hpos : 0 < z.re := hz
  have hs := (partialGamma_add_upperGamma (z+1) x hx (by simp; linarith)).2
  rw [lowerGamma_add_one z x hx hpos, Gamma_add_one z (by rintro rfl; simp at hpos),
    ← (partialGamma_add_upperGamma z x hx hpos).2] at hs
  change upperGamma (z + 1) x = z * upperGamma z x + Real.exp (-x) * (x : ℂ) ^ z
  linear_combination hs

-- After removing half the exponential, the remaining weight decreases for t ≥ x.
private lemma cutMajorant {x t p : ℝ} (hx : 0 < x) (ht : x < t) (hp : p ≤ x / 2) :
    Real.exp (-t) * t ^ p ≤
      (Real.exp ((-1 / 2) * x) * x ^ p) * Real.exp ((-1 / 2) * t) := by
  have ht0 := hx.trans ht
  have hlog := Real.log_le_sub_one_of_pos (div_pos ht0 hx)
  rw [Real.log_div ht0.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at hlog
  have hmul := mul_le_mul_of_nonneg_left hp
    (sub_nonneg.mpr (Real.log_le_log hx ht.le))
  rw [Real.rpow_def_of_pos ht0, Real.rpow_def_of_pos hx, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

theorem upperGamma_uniform_bound (K : Set ℂ) (hK : IsCompact K) :
    ∃ C X : ℝ, 0 < C ∧ 0 < X ∧
    ∀ x : ℝ, X ≤ x → ∀ a ∈ K, ‖upperGamma a x‖ ≤ C * (Real.exp (-x) * x ^ (a.re - 1)) := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := fun z => z.re - 1) (by fun_prop)
  refine ⟨2, max 1 (2*M), by norm_num, lt_max_of_lt_left zero_lt_one, ?_⟩
  intro x hx a ha
  have hx0 := zero_lt_one.trans_le ((le_max_left _ _).trans hx)
  have hp : a.re - 1 ≤ x / 2 := by
    have h := hM a ha
    simp only [Real.norm_eq_abs] at h
    linarith [le_abs_self (a.re - 1), (le_max_right _ _).trans hx]
  have hn : (-1 / 2 : ℝ) < 0 := by norm_num
  have hi := (integrableOn_exp_mul_Ioi hn x).const_mul
    (Real.exp ((-1 / 2) * x) * x ^ (a.re - 1))
  unfold upperGamma
  refine (norm_integral_le_of_norm_le hi ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := x))] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      norm_cpow_eq_rpow_re_of_pos (hx0.trans ht), sub_re, one_re]
    exact cutMajorant hx0 ht hp
  · rw [integral_const_mul, integral_exp_mul_Ioi hn]
    rw [show -x = (-1/2)*x + (-1/2)*x by ring, Real.exp_add]
    exact le_of_eq (by ring)

end JointExpansions.AN14

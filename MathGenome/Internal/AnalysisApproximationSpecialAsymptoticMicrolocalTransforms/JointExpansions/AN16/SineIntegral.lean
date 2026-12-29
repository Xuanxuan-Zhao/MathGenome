import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SineIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue

open Filter MeasureTheory Real Topology Set
namespace JointExpansions.AN16

private lemma dampedCos {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ w in Ioi (0 : ℝ), exp (-a * w) * cos (b * w)) = a / (a^2 + b^2) := by
  let z : ℂ := -↑a + ↑b * Complex.I
  have hz : z.re < 0 := by simp [z, ha]
  have h := integral_re (integrableOn_exp_mul_complex_Ioi hz 0)
  rw [integral_exp_mul_complex_Ioi hz] at h
  simp only [RCLike.re_to_complex, Complex.exp_re] at h
  simpa [z, Complex.div_re, Complex.normSq_apply, sq] using h

private lemma dampedInt {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IntegrableOn (fun w => exp (-a * w) * (sin (b * w) / w)) (Ioi (0 : ℝ)) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).integrable.mul_const |b|).mono'
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  change 0 < w at hw
  simp only [norm_mul, norm_div, Real.norm_eq_abs, abs_of_pos (exp_pos _), abs_of_pos hw]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (div_le_iff₀ hw).mpr (by simpa [abs_mul, abs_of_pos hw] using
    (abs_sin_le_abs (x := b * w)))

private lemma dampedDeriv {a : ℝ} (ha : 0 < a) (b : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ w in Ioi (0 : ℝ), exp (-a * w) * (sin (x * w) / w))
      (a / (a^2 + b^2)) b := by
  rw [← dampedCos ha b]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x w : ℝ => exp (-a * w) * (sin (x * w) / w))
    (F' := fun x w => exp (-a * w) * cos (x * w))
    (μ := volume.restrict (Ioi 0)) (x₀ := b) univ_mem
    (.of_forall fun x => (dampedInt ha x).aestronglyMeasurable)
    (dampedInt ha b) (by fun_prop) ?_
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).integrable ?_).2
  · exact .of_forall fun w x _ => by
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    intro x _
    have hn : w ≠ 0 := ne_of_gt hw
    simpa [hn] using ((((hasDerivAt_id' x).mul_const w).sin.div_const w).const_mul
      (exp (-a * w)))

theorem dampedSineIntegral (a b : ℝ) (ha : 0 < a) :
    (∫ w in Ioi (0 : ℝ), exp (-a * w) * (sin (b * w) / w)) = arctan (b / a) := by
  have hd (x : ℝ) : HasDerivAt (fun t => arctan (t / a)) (a / (a^2 + x^2)) x := by
    convert (hasDerivAt_arctan (x / a)).comp x ((hasDerivAt_id' x).div_const a) using 1
    · rfl
    field_simp
  exact isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (fun x _ => (dampedDeriv ha x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
    (fun x _ => (dampedDeriv ha x).deriv.trans (hd x).deriv.symm)
    (mem_univ 0) (by simp) (mem_univ b)

theorem sineIntegralTail (a B R : ℝ) (ha : 0 ≤ a) (hB : 0 < B) (hR : B ≤ R) :
    |∫ w in B..R, exp (-a * w) * (sin w / w)| ≤ 3 / B := by
  have hm : AntitoneOn (fun w => exp (-a * w) / w) (Icc B R) := by
    intro x hx y hy hxy
    exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr ha)))
      (hB.trans_le hx.1) hxy
  obtain ⟨t, _, ht⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn (f := fun w => exp (-a * w) / w) hR
    (div_nonneg (exp_pos _).le (hB.le.trans hR)) hm (continuous_sin.intervalIntegrable B R)
  simp_rw [← mul_div_assoc, ← div_mul_eq_mul_div]
  rw [ht, integral_sin, abs_mul, abs_of_pos (div_pos (exp_pos _) hB), div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hB.le
  have he : exp (-a * B) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hB.le)
  refine (mul_le_of_le_one_left (abs_nonneg _) he).trans ?_
  exact (abs_sub _ _).trans ((add_le_add (abs_cos_le_one _) (abs_cos_le_one _)).trans
    (by norm_num))

private lemma dampedError {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    |arctan (1 / a) - ∫ w in (0 : ℝ)..B, exp (-a * w) * (sin w / w)| ≤ 3 / B := by
  have hi := dampedInt ha 1
  simp only [one_mul] at hi
  rw [← dampedSineIntegral a 1 ha]
  simp only [one_mul]
  apply le_of_tendsto ((intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).sub
    tendsto_const_nhds).abs
  filter_upwards [eventually_ge_atTop B] with R hR
  have hb := (intervalIntegrable_iff_integrableOn_Ioc_of_le hB.le).mpr
    (hi.mono_set Ioc_subset_Ioi_self)
  have hr := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
    (hi.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hB.le)))
  simp only [id_eq, ← intervalIntegral.integral_add_adjacent_intervals hb hr,
    add_sub_cancel_left]
  exact sineIntegralTail a B R ha.le hB hR

private lemma undampedError {B : ℝ} (hB : 0 < B) :
    |π / 2 - ∫ w in (0 : ℝ)..B, sin w / w| ≤ 3 / B := by
  have ht : Tendsto (fun a : ℝ => ∫ w in (0 : ℝ)..B, exp (-a * w) * (sin w / w))
      (𝓝[>] 0) (𝓝 (∫ w in (0 : ℝ)..B, sin w / w)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact .of_forall fun a => by fun_prop
    · filter_upwards [self_mem_nhdsWithin] with a ha
      apply Eventually.of_forall
      intro w hw
      rw [uIoc_of_le hB.le] at hw
      have hw' : 0 < w := hw.1
      simp only [norm_mul, norm_div, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact (mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt ha)) hw'.le))).trans
        ((div_le_one (abs_pos.mpr hw'.ne')).mpr abs_sin_le_abs)
    · exact intervalIntegrable_const
    · apply Eventually.of_forall
      intro w _
      have hc : Continuous (fun a : ℝ => exp (-a * w) * (sin w / w)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hl : Tendsto (fun a : ℝ => arctan (1 / a)) (𝓝[>] 0) (𝓝 (π / 2)) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  apply le_of_tendsto (hl.sub ht).abs
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact dampedError ha hB

theorem tendsto_sineIntegral :
    Tendsto (fun R : ℝ => ∫ w in (0 : ℝ)..R, sin w / w) atTop (𝓝 (π / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun R : ℝ => 3 / R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually (gt_mem_nhds hε)] with R hR he
  rw [dist_comm, Real.dist_eq]
  exact (undampedError hR).trans_lt he

end JointExpansions.AN16

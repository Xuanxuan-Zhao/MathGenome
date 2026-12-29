import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.SineTail
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Filter MeasureTheory Topology Set Real
namespace JointExpansions.AN16
noncomputable section

private def wave (z : ℂ) (x : ℝ) := (x : ℂ) ^ z * (sin x : ℂ)

private lemma wave_cont (z : ℂ) {x : ℝ} (hx : 0 < x) : ContinuousAt (wave z) x :=
  (Complex.continuousAt_ofReal_cpow_const x z (.inr hx.ne')).mul
    (Complex.continuous_ofReal.comp continuous_sin).continuousAt

private lemma wave_abs {z : ℂ} : IntegrableOn (wave z) (Ioi 1) ↔ z.re < -1 := by
  constructor
  · intro h
    by_contra! hz
    let a := 1 + π / 2
    have ha : 0 < a := by unfold a; positivity
    have h₁ : IntegrableOn (wave z) (Ioi a) :=
      h.mono_set (Ioi_subset_Ioi (by unfold a; linarith [pi_pos]))
    have h₂ : IntegrableOn (fun x => wave z (x + -(π / 2))) (Ioi a) := by
      apply (((measurePreserving_add_right (volume : Measure ℝ) (-(π / 2))).integrableOn_comp_preimage
        (MeasurableEquiv.addRight _).measurableEmbedding).mpr h).mono_set
      intro x hx
      change 1 < x + -(π / 2)
      change 1 + π / 2 < x at hx
      linarith
    have hi : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioi a) := by
      refine (h₁.norm.add h₂.norm).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      change 1 + π / 2 < x at hx
      have hx' : 1 ≤ x := by linarith [pi_pos]
      have hy : 1 ≤ x + -(π / 2) := by linarith
      have hxp : 0 < x := by linarith
      have hyp : 0 < x - π / 2 := by linarith
      have hs : 1 ≤ |sin x| + |cos x| := by
        nlinarith [sq_abs (sin x), sq_abs (cos x), sin_sq_add_cos_sq x,
          abs_sin_le_one x, abs_cos_le_one x, abs_nonneg (sin x), abs_nonneg (cos x)]
      change ‖x ^ (-1 : ℝ)‖ ≤ ‖wave z x‖ + ‖wave z (x + -(π / 2))‖
      rw [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hxp.le _)]
      simp only [wave, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxp,
        Complex.norm_cpow_eq_rpow_re_of_pos hyp, Complex.norm_real, Real.norm_eq_abs,
        ← sub_eq_add_neg, sin_sub_pi_div_two, abs_neg]
      calc
        _ ≤ x ^ (-1 : ℝ) * (|sin x| + |cos x|) := le_mul_of_one_le_right (by positivity) hs
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hx' hz)
            (abs_nonneg _)) (mul_le_mul_of_nonneg_right
              ((rpow_le_rpow_of_nonpos (by linarith : 0 < x - π / 2)
                (by linarith [pi_pos] : x - π / 2 ≤ x) (by norm_num : (-1 : ℝ) ≤ 0)).trans
                (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x - π / 2) hz)) (abs_nonneg _))
    exact (lt_irrefl _) ((integrableOn_Ioi_rpow_iff ha).mp hi)
  · intro hz
    exact (integrableOn_Ioi_cpow_of_lt hz zero_lt_one).mul_bdd
      (g := fun x => (sin x : ℂ)) (by fun_prop) (c := 1)
      (Eventually.of_forall fun x => by simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_sin_le_one x)

private lemma wave_conv {z : ℂ} (hz : z.re < 0) :
    ∃ L, Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, wave z x) atTop (𝓝 L) := by
  let u := fun x : ℝ => (x : ℂ) ^ z
  let v := fun x : ℝ => - (cos x : ℂ)
  let d := fun x : ℝ => z * (x : ℂ) ^ (z - 1)
  have hd : IntegrableOn d (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt (a := z - 1) (by simp; linarith) zero_lt_one).const_mul z
  have hi : IntegrableOn (fun x => d x * v x) (Ioi 1) :=
    hd.mul_bdd (g := v) (by unfold v; fun_prop) (c := 1)
      (Eventually.of_forall fun x => by
        simpa only [v, norm_neg, Complex.norm_real, Real.norm_eq_abs] using abs_cos_le_one x)
  have ht : Tendsto (fun x => u x * v x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x : ℝ => x ^ z.re) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [u, v, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hx]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one x)
    · simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr hz)
  refine ⟨_, ((ht.sub_const (u 1 * v 1)).sub
    (intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
  symm
  have hp : ∀ x ∈ uIcc 1 R, 0 < x := by
    rw [uIcc_of_le hR]
    exact fun x hx => zero_lt_one.trans_le hx.1
  refine intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := u) (v := v) (u' := d) (v' := fun x => (sin x : ℂ))
    (fun x hx => (Complex.continuousAt_ofReal_cpow_const x z
      (.inr (hp x hx).ne')).continuousWithinAt) (by unfold v; fun_prop) ?_ ?_ ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  · intro x hx
    exact hasDerivAt_ofReal_cpow_const (hp x (Ioo_subset_Icc_self hx)).ne'
      (by intro he; simp [he] at hz)
  · intro x _
    simpa only [v, Complex.ofReal_neg, neg_neg] using! (hasDerivAt_cos x).ofReal_comp.neg
  · exact ContinuousOn.intervalIntegrable (fun x hx =>
      (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const x (z - 1)
        (.inr (hp x hx).ne'))).continuousWithinAt)

private lemma half_period {z : ℂ} (hz : 0 ≤ z.re) (b : ℕ → ℝ)
    (hb : Tendsto b atTop atTop) (hb' : ∀ n, b n = n * (2 * π)) :
    Tendsto (fun n => (∫ x in b n..b n + π, wave z x) / (b n : ℂ) ^ z)
      atTop (𝓝 2) := by
  let F := fun n x => wave z (b n + x) / (b n : ℂ) ^ z
  have he (n : ℕ) (hn : 0 < b n) (x : ℝ) (hx : 0 < x) :
      F n x = (((b n + x) / b n : ℝ) : ℂ) ^ z * (sin x : ℂ) := by
    unfold F wave
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity) hn.le,
      mul_div_right_comm, add_comm (b n) x, hb', sin_add_nat_mul_two_pi]
  have ht : Tendsto (fun n => ∫ x in (0 : ℝ)..π, F n x) atTop
      (𝓝 (∫ x in (0 : ℝ)..π, (sin x : ℂ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => (2 : ℝ) ^ z.re) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
      intro x hx
      rw [uIoc_of_le pi_pos.le] at hx
      exact (((wave_cont z (add_pos hn hx.1)).comp
        (continuousAt_const.add continuousAt_id)).div_const _).continuousWithinAt
    · filter_upwards [hb.eventually (eventually_ge_atTop π)] with n hn
      apply Eventually.of_forall
      intro x hx
      rw [uIoc_of_le pi_pos.le] at hx
      have hn' := pi_pos.trans_le hn
      have hx' := hx.1
      rw [he n hn' x hx', norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
        Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one x)).trans
        (rpow_le_rpow (by positivity) ((div_le_iff₀ hn').mpr (by linarith [hx.2])) hz)
    · apply Eventually.of_forall
      intro x hx
      rw [uIoc_of_le pi_pos.le] at hx
      have hr : Tendsto (fun n => (b n + x) / b n) atTop (𝓝 1) := by
        have ht := (tendsto_const_nhds (x := (1 : ℝ))).add (hb.const_div_atTop x)
        rw [add_zero] at ht
        refine ht.congr' ?_
        filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
        rw [add_div, div_self hn.ne']
      have ht := ((Complex.continuousAt_ofReal_cpow_const 1 z
        (.inr one_ne_zero)).tendsto.comp hr).mul_const (sin x : ℂ)
      simp only [Complex.ofReal_one, Complex.one_cpow, one_mul] at ht
      refine ht.congr' ?_
      filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
      exact (he n hn x hx.1).symm
  rw [intervalIntegral.integral_ofReal, integral_sin, cos_zero, cos_pi] at ht
  norm_num at ht
  refine ht.congr (fun n => ?_)
  unfold F
  rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_add_left, add_zero]

private lemma wave_necessary {z L : ℂ}
    (h : Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, wave z x) atTop (𝓝 L)) :
    z.re < 0 := by
  by_contra! hz
  let b := fun n : ℕ => (n : ℝ) * (2 * π)
  have hb : Tendsto b atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hbπ : Tendsto (fun n => b n + π) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right pi_pos.le) hb
  have hd := (h.comp hbπ).sub (h.comp hb)
  rw [sub_self] at hd
  have hi (R : ℝ) (hR : 1 ≤ R) : IntervalIntegrable (wave z) volume 1 R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR]
    exact fun x hx => (wave_cont z (zero_lt_one.trans_le hx.1)).continuousWithinAt
  have ht : Tendsto (fun n => ∫ x in b n..b n + π, wave z x) atTop (𝓝 0) := by
    refine hd.congr' ?_
    filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
    exact intervalIntegral.integral_interval_sub_left
      (hi (b n + π) (by linarith [pi_pos])) (hi _ hn)
  have hzero : Tendsto (fun n => (∫ x in b n..b n + π, wave z x) / (b n : ℂ) ^ z)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_zero_iff_norm_tendsto_zero.mp ht)
    filter_upwards [hb.eventually (eventually_ge_atTop 1)] with n hn
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hn)]
    exact div_le_self (norm_nonneg _) (Real.one_le_rpow hn hz)
  have := tendsto_nhds_unique hzero (half_period hz b hb (fun _ => rfl))
  norm_num at this

theorem sineTail : sineTailSpec := by
  intro s
  change ((∃ L : ℂ, Tendsto (fun R : ℝ => ∫ x in (1 : ℝ)..R, wave (-s - 1) x)
    atTop (𝓝 L)) ↔ -1 < s.re) ∧ (IntegrableOn (wave (-s - 1)) (Ioi 1) ↔ 0 < s.re)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨L, h⟩
    have hn := wave_necessary h
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re] at hn
    linarith
  · intro h
    apply wave_conv
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  · rw [wave_abs, Complex.sub_re, Complex.neg_re, Complex.one_re]
    constructor <;> intro h <;> linarith

end
end JointExpansions.AN16

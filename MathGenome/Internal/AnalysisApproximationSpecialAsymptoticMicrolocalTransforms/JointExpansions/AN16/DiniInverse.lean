import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.DiniInverse
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SineIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

open Filter MeasureTheory Complex Set Topology
namespace JointExpansions.AN16
noncomputable section

private lemma kernel (R v : ℝ) (hv : v ≠ 0) :
    (∫ ξ in -R..R, exp (I * ↑v * ↑ξ)) = 2 * ↑(Real.sin (R*v)) / ↑v := by
  have h : (v : ℂ) ≠ 0 := by exact_mod_cast hv
  rw [integral_exp_mul_complex (mul_ne_zero I_ne_zero h), ofReal_neg, ofReal_sin,
    Complex.sin, ofReal_mul, show I * ↑v * ↑R = ↑R * ↑v * I by ring,
    show I * ↑v * -↑R = -(↑R * ↑v) * I by ring]
  field_simp
  ring_nf
  simp [I_sq, sub_eq_add_neg]

private lemma halves {f : ℝ → ℂ} (hf : Integrable f) (u : ℝ) :
    (∫ x, f x) = ∫ v in Ioi (0 : ℝ), f (u-v) + f (u+v) := by
  rw [integral_add (hf.comp_sub_left u).integrableOn (hf.comp_add_left u).integrableOn]
  have e := integral_comp_neg_Ioi 0 (fun v => f (u+v))
  simp only [neg_zero, ← sub_eq_add_neg] at e
  rw [e, intervalIntegral.integral_Iic_add_Ioi (hf.comp_add_left u).integrableOn
    (hf.comp_add_left u).integrableOn, integral_add_left_eq_self]

private lemma truncated {g : ℝ → ℂ} (hg : Integrable g) (u R : ℝ) (hR : 0 < R) :
    (∫ ξ in -R..R, exp (I * ↑(u * ξ)) * ∫ x : ℝ, exp (-I * ↑(x * ξ)) * g x) =
    2 * ∫ v in Ioi (0 : ℝ), ↑(Real.sin (R*v)) * ((g (u-v) + g (u+v)) / ↑v) := by
  let μ : Measure ℝ := volume.restrict (Ioc (-R) R)
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  let F := fun ξ x : ℝ => exp (I * ↑(u-x) * ↑ξ) * g x
  have hi : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply (hg.comp_snd μ).bdd_mul (c := 1) (f := fun p : ℝ × ℝ =>
      exp (I * ↑(u-p.2) * ↑p.1)) (by fun_prop)
    filter_upwards with p
    rw [mul_comm I, mul_right_comm, ← ofReal_mul, norm_exp_ofReal_mul_I]
  have hle : -R ≤ R := by linarith
  rw [intervalIntegral.integral_of_le hle]
  trans ∫ ξ, ∫ x, F ξ x ∂volume ∂μ
  · apply integral_congr_ae
    filter_upwards with ξ
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    unfold F
    rw [← mul_assoc, ← exp_add, ofReal_sub, ofReal_mul, ofReal_mul]
    ring_nf
  rw [integral_integral_swap hi, halves (f := fun y => ∫ x, F x y ∂μ) hi.integral_prod_right u, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hn : v ≠ 0 := ne_of_gt hv
  change (∫ ξ, F ξ (u-v) ∂μ) + (∫ ξ, F ξ (u+v) ∂μ) = _
  unfold F μ
  rw [sub_sub_cancel, show u - (u+v) = -v by ring, integral_mul_const, integral_mul_const,
    ← intervalIntegral.integral_of_le hle, ← intervalIntegral.integral_of_le hle,
    kernel R v hn, kernel R (-v) (neg_ne_zero.mpr hn), mul_neg, Real.sin_neg,
    ofReal_neg, ofReal_neg]
  ring

private lemma oscillation {s : Set ℝ} (hs : MeasurableSet s) {f : ℝ → ℂ}
    (hf : IntegrableOn f s) :
    Tendsto (fun R : ℝ => ∫ v in s, ↑(Real.sin (R*v)) * f v) atTop (𝓝 0) := by
  have h := Real.tendsto_integral_exp_smul_cocompact (s.indicator f)
  rw [cocompact_eq_atBot_atTop] at h
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul] at h
  have ht : Tendsto (fun R : ℝ => R / (2 * Real.pi)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have hl := ((h.comp (ht.mono_right le_sup_right)).sub
    (h.comp ((tendsto_neg_atTop_atBot.comp ht).mono_right le_sup_left))).mul_const (I / 2)
  rw [sub_zero, zero_mul] at hl
  apply hl.congr'
  filter_upwards with R
  have hi (w : ℝ) : Integrable (fun v => exp (↑(2 * Real.pi * -(v*w)) * I) *
      s.indicator f v) :=
    (hf.integrable_indicator hs).bdd_mul (c := 1) (by fun_prop)
      (.of_forall fun v => (norm_exp_ofReal_mul_I _).le)
  simp only [Function.comp_apply]
  rw [← integral_sub (hi _) (hi _), ← integral_mul_const, ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : v ∈ s
  · rw [indicator_of_mem hv, indicator_of_mem hv, ofReal_sin, Complex.sin,
      show 2 * Real.pi * -(v * (R / (2 * Real.pi))) = -(R*v) by
        field_simp,
      show 2 * Real.pi * -(v * -(R / (2 * Real.pi))) = R*v by
        field_simp, ofReal_neg]
    ring
  · simp [hv]

private lemma sinInt {s : Set ℝ} {f : ℝ → ℂ} (hf : IntegrableOn f s) (R : ℝ) :
    IntegrableOn (fun v => ↑(Real.sin (R*v)) * f v) s := by
  apply Integrable.bdd_mul hf (c := 1) (by fun_prop)
  filter_upwards with v
  rw [norm_real, Real.norm_eq_abs]
  exact Real.abs_sin_le_one _

private lemma mainTerm {R δ : ℝ} (hr : 0 < R) (hd : 0 < δ) (c : ℂ) :
    IntegrableOn (fun v => ↑(Real.sin (R*v) / v) * c) (Ioc 0 δ) ∧
    (∫ v in Ioc 0 δ, ↑(Real.sin (R*v) / v) * c) =
      ↑(∫ w in (0 : ℝ)..R*δ, Real.sin w / w) * c := by
  constructor
  · apply Integrable.mul_const
    apply (integrableOn_const (μ := volume) (s := Ioc 0 δ) (C := R)
      (by simp)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    have hv' : 0 < v := hv.1
    rw [norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hv', div_le_iff₀ hv']
    exact Real.abs_sin_le_abs.trans_eq (abs_of_pos (mul_pos hr hv'))
  · rw [integral_mul_const, ← intervalIntegral.integral_of_le hd.le,
      intervalIntegral.integral_ofReal]
    congr 2
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := δ)
      (fun w => Real.sin w / w) hr.ne'
    rw [mul_zero, smul_eq_mul, ← div_eq_inv_mul, eq_div_iff hr.ne'] at h
    rw [← h, ← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro v _
    dsimp only
    rw [mul_comm R v, ← div_div, div_mul_cancel₀ _ hr.ne']


private lemma errors {g : ℝ → ℂ} {u δ : ℝ} {a b : ℂ}
    (hg : Integrable g) (hd : 0 < δ)
    (h : IntegrableOn (fun v => (‖g (u - v) - a‖ + ‖g (u + v) - b‖) / v) (Ioc 0 δ)) :
    IntegrableOn (fun v => ((g (u-v) - a) + (g (u+v) - b)) / ↑v) (Ioc 0 δ) ∧
    IntegrableOn (fun v => (g (u-v) + g (u+v)) / ↑v) (Ioi δ) := by
  have hm := (hg.comp_sub_left u).aestronglyMeasurable
  have hp := (hg.comp_add_left u).aestronglyMeasurable
  have hv : AEStronglyMeasurable (fun v : ℝ => (v : ℂ)) volume := by fun_prop
  constructor
  · apply Integrable.mono' h ((((hm.sub aestronglyMeasurable_const).add
      (hp.sub aestronglyMeasurable_const)).aemeasurable.div hv.aemeasurable).aestronglyMeasurable.restrict)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hmem
    have hv' : 0 < v := hmem.1
    simp only [Pi.div_apply, Pi.add_apply, Pi.sub_apply]
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hv']
    exact div_le_div_of_nonneg_right (norm_add_le _ _) hv'.le
  · have hi := ((hg.comp_sub_left u).add (hg.comp_add_left u)).norm.div_const δ
    apply Integrable.mono' (hi.integrableOn (s := Ioi δ)) (((hm.add hp).aemeasurable.div hv.aemeasurable).aestronglyMeasurable.restrict)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hmem
    have hv' : δ < v := hmem
    simp only [Pi.div_apply, Pi.add_apply]
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos (hd.trans hv')]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hd hv'.le


theorem diniInverse : Specs.JointExpansions.AN16.diniInverse := by
  intro g u a b δ hg hd h
  obtain ⟨hn, hf⟩ := errors hg hd h
  have ht : Tendsto (fun R : ℝ => R*δ) atTop atTop := tendsto_id.atTop_mul_const hd
  have hm := (continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_sineIntegral.comp ht)).mul_const (a+b)
  have hl := (((oscillation measurableSet_Ioc hn).add hm).add
    (oscillation measurableSet_Ioi hf)).const_mul (2 : ℂ)
  have lim := hl.const_mul (2 * (Real.pi : ℂ))⁻¹
  rw [zero_add, add_zero, ofReal_div, ofReal_ofNat,
    show (2 * (Real.pi : ℂ))⁻¹ * (2 * (↑Real.pi / 2 * (a+b))) = (a+b)/2 by
      have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hr
  simp only [Function.comp_apply]
  rw [truncated hg u R hr]
  congr 1
  congr 1
  obtain ⟨hi, he⟩ := mainTerm hr hd (a+b)
  rw [← he, ← integral_add (sinInt hn R) hi]
  have eq : (fun v : ℝ => ↑(Real.sin (R*v)) * (((g (u-v) - a) + (g (u+v) - b)) / ↑v)
      + ↑(Real.sin (R*v) / v) * (a+b)) =
      (fun v => ↑(Real.sin (R*v)) * ((g (u-v) + g (u+v)) / ↑v)) := by
    funext v
    rw [ofReal_div]
    ring
  have hi' := (sinInt hn R).add hi
  change IntegrableOn (fun v : ℝ => ↑(Real.sin (R*v)) *
    (((g (u-v) - a) + (g (u+v) - b)) / ↑v) + ↑(Real.sin (R*v) / v) * (a+b)) (Ioc 0 δ) at hi'
  rw [eq] at hi' ⊢
  have dis : Disjoint (Ioc 0 δ) (Ioi δ) :=
    disjoint_left.mpr fun _ hx hy => hx.2.not_gt hy
  rw [← setIntegral_union dis measurableSet_Ioi hi' (sinInt hf R), Ioc_union_Ioi_eq_Ioi hd.le]

end
end JointExpansions.AN16



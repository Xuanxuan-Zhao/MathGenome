import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C01_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C03_01
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace JointExpansions.AN16

private theorem fromKernel {s : ℂ} {f : ℝ → ℂ}
    (h : Integrable (fun t : ℝ => Complex.exp (-s*t) * f t) halfLine) :
    LaplaceMem s.re 1 f ∧ laplaceNorm s.re 1 f =
      ENNReal.ofReal (∫ t : ℝ, ‖Complex.exp (-s*t) * f t‖ ∂halfLine) := by
  have hm : AEStronglyMeasurable f halfLine := by
    have hm := (show Measurable (fun t : ℝ => Complex.exp (s*t)) by
      fun_prop).aestronglyMeasurable
        (μ := halfLine)
    apply (hm.mul h.aestronglyMeasurable).congr
    filter_upwards with t
    rw [Pi.mul_apply, ← mul_assoc, ← Complex.exp_add, neg_mul s, add_neg_cancel, Complex.exp_zero, one_mul]
  have hw : AEStronglyMeasurable (laplaceWeight s.re f) halfLine :=
    (show Measurable (fun t : ℝ => Real.exp (-s.re*t)) by fun_prop).aestronglyMeasurable.smul hm
  have he := eLpNorm_congr_norm_ae (p := 1) hw h.aestronglyMeasurable (by
    filter_upwards with t
    simp [laplaceWeight, Complex.norm_exp])
  refine ⟨⟨le_rfl, by simp, hm, he.trans_lt (memLp_one_iff_integrable.mpr h)⟩, ?_⟩
  rw [laplaceNorm, he, eLpNorm_one_eq_lintegral_enorm h.aestronglyMeasurable,
    ofReal_integral_norm_eq_lintegral_enorm h]

theorem laplaceScaling : Expected.laplaceScaling := by
  intro f s r hr hf
  let k := fun u : ℝ => Complex.exp (-(s/r)*u) * f u
  have he : (fun t : ℝ => Complex.exp (-s*t) * f (r*t)) = fun t => k (r*t) := by
    funext t
    have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    dsimp [k]
    rw [Complex.ofReal_mul, ← mul_assoc, neg_mul (s / (r : ℂ)), div_mul_cancel₀ _ hn]
  constructor
  · apply (fromKernel (s := s) (f := fun t => f (r*t)) ?_).1
    rw [he]
    apply (integrableOn_Ioi_comp_mul_left_iff k 0 hr).mpr
    rw [mul_zero]
    exact absoluteLaplace f _ hf
  · unfold laplace
    rw [he, halfLine, integral_comp_mul_left_Ioi k 0 hr, mul_zero, Complex.real_smul,
      Complex.ofReal_inv]

theorem laplaceShift : Expected.laplaceShift := by
  intro f s a hf
  have he : (fun t : ℝ => Complex.exp (-s*t) * (Complex.exp (a*t) * f t)) =
      fun t : ℝ => Complex.exp (-(s-a)*t) * f t := by
    funext t
    rw [← mul_assoc, ← Complex.exp_add, ← add_mul, neg_sub, sub_eq_neg_add]
  constructor
  · apply (fromKernel (s := s) (f := fun t => Complex.exp (a*t) * f t) ?_).1
    rw [he]
    exact absoluteLaplace f _ hf
  · unfold laplace
    rw [he]

theorem laplaceDelay : Expected.laplaceDelay := by
  intro f s d hd hf g
  let k := fun u : ℝ => Complex.exp (-s*u) * f u
  let b := Complex.exp (-(d : ℂ)*s)
  have hp := (measurePreserving_add_right (volume : Measure ℝ) (-d)).restrict_preimage
    (measurableSet_Ioi (a := (0 : ℝ)))
  have hs : (fun t : ℝ => t + -d) ⁻¹' Ioi 0 = Ioi d := by
    ext t
    simp [← sub_eq_add_neg]
  rw [hs] at hp
  have hr : halfLine.restrict (Ioi d) = volume.restrict (Ioi d) :=
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hd)
  have he : (fun t : ℝ => Complex.exp (-s*t) * g t) =
      (Ioi d).indicator (fun t : ℝ => b * k (t + -d)) := by
    funext t
    by_cases ht : t ∈ Ioi d
    · simp only [g, indicator_of_mem ht, b, k, ← mul_assoc, ← Complex.exp_add,
        Complex.ofReal_add, Complex.ofReal_neg]
      congr 2
      ring
    · simp [g, indicator_of_notMem ht]
  constructor
  · apply (fromKernel (s := s) (f := g) ?_).1
    rw [he, integrable_indicator_iff measurableSet_Ioi, IntegrableOn, hr]
    have hk : Integrable k halfLine := absoluteLaplace f s hf
    exact ((hp.integrable_comp hk.aestronglyMeasurable).mpr hk).const_mul b
  · unfold laplace
    rw [he, integral_indicator measurableSet_Ioi, hr, integral_const_mul,
      hp.integral_comp (Homeomorph.addRight (-d)).measurableEmbedding k]
    rfl

private instance halfLineSigma : SigmaFinite halfLine := by
  unfold halfLine
  infer_instance

private def triangle (s : ℂ) (f : ℝ → ℂ) (p : ℝ × ℝ) :=
  if p.1 < p.2 then Complex.exp (-s*p.2) * f p.1 else 0

private theorem horizontal (s : ℂ) (f : ℝ → ℂ) (t : ℝ) :
    (∫ u, triangle s f (u,t) ∂halfLine) =
      Complex.exp (-s*t) * ∫ u in Ioo 0 t, f u := by
  have he : (fun u => triangle s f (u,t)) =
      (Iio t).indicator (fun u : ℝ => Complex.exp (-s*t) * f u) := by
    funext u
    simp [triangle, indicator]
  rw [he, integral_indicator measurableSet_Iio, halfLine, Measure.restrict_restrict
    measurableSet_Iio, inter_comm, Ioi_inter_Iio, integral_const_mul]

private theorem vertical {s : ℂ} (hs : 0 < s.re) (f : ℝ → ℂ) {u : ℝ} (hu : 0 < u) :
    Integrable (fun t => triangle s f (u,t)) halfLine ∧
    (∫ t, triangle s f (u,t) ∂halfLine) = Complex.exp (-s*u) * f u / s ∧
    (∫ t, ‖triangle s f (u,t)‖ ∂halfLine) =
      s.re⁻¹ * ‖Complex.exp (-s*u) * f u‖ := by
  have hn : (-s).re < 0 := by simpa
  have hr : halfLine.restrict (Ioi u) = volume.restrict (Ioi u) :=
    Measure.restrict_restrict_of_subset (Ioi_subset_Ioi hu.le)
  have he : (fun t => triangle s f (u,t)) =
      (Ioi u).indicator (fun t : ℝ => Complex.exp (-s*t) * f u) := by
    funext t
    simp [triangle, indicator]
  have hen : (fun t => ‖triangle s f (u,t)‖) =
      (Ioi u).indicator (fun t : ℝ => Real.exp (-s.re*t) * ‖f u‖) := by
    funext t
    by_cases ht : u < t <;> simp [triangle, indicator, ht, Complex.norm_exp]
  rw [he, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    integral_indicator measurableSet_Ioi, hr, integral_mul_const, integral_exp_mul_complex_Ioi hn]
  refine ⟨(integrableOn_exp_mul_complex_Ioi hn u).mul_const _, by ring, ?_⟩
  rw [hen, integral_indicator measurableSet_Ioi, hr, integral_mul_const,
    integral_exp_mul_Ioi (neg_neg_of_pos hs), norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

private theorem triangle_integrable {s : ℂ} (hs : 0 < s.re) {f : ℝ → ℂ}
    (hf : LaplaceMem s.re 1 f) : Integrable (triangle s f) (halfLine.prod halfLine) := by
  have hm : AEStronglyMeasurable (triangle s f) (halfLine.prod halfLine) := by
    have h := (show Measurable (fun p : ℝ × ℝ => Complex.exp (-s*p.2)) by
      fun_prop).aestronglyMeasurable (μ := halfLine.prod halfLine)
    exact (h.mul hf.2.2.1.comp_fst).indicator
      (show MeasurableSet {p : ℝ × ℝ | p.1 < p.2} from measurableSet_lt measurable_fst measurable_snd)
  apply (integrable_prod_iff hm).mpr
  have hu : ∀ᵐ u ∂halfLine, 0 < u := ae_restrict_mem measurableSet_Ioi
  refine ⟨hu.mono fun u h => (vertical hs f h).1, ?_⟩
  apply ((absoluteLaplace f s hf).norm.const_mul s.re⁻¹).congr
  exact hu.mono fun u h => (vertical hs f h).2.2.symm

theorem laplacePrimitive : Expected.laplacePrimitive := by
  intro f c hc hf F
  have hu : ∀ᵐ u ∂halfLine, 0 < u := ae_restrict_mem measurableSet_Ioi
  have hr : 0 < (c : ℂ).re := hc
  have ht := triangle_integrable hr hf
  have hF : Integrable (fun t : ℝ => Complex.exp (-(c : ℂ)*t) * F t) halfLine :=
    ht.integral_prod_right.congr (Eventually.of_forall (horizontal _ _))
  obtain ⟨hm, hn⟩ := fromKernel (s := (c : ℂ)) (f := F) hF
  refine ⟨hm, ?_, ?_⟩
  · have he : (∫ p, ‖triangle c f p‖ ∂halfLine.prod halfLine) =
        c⁻¹ * ∫ u : ℝ, ‖Complex.exp (-(c : ℂ)*u) * f u‖ ∂halfLine := by
      rw [integral_prod _ ht.norm, ← integral_const_mul]
      exact integral_congr_ae (hu.mono fun u h => (vertical hr f h).2.2)
    have hle : (∫ t : ℝ, ‖Complex.exp (-(c : ℂ)*t) * F t‖ ∂halfLine) ≤
        ∫ p, ‖triangle c f p‖ ∂halfLine.prod halfLine := by
      rw [integral_prod_symm _ ht.norm]
      apply integral_mono hF.norm ht.norm.integral_prod_right
      intro t
      dsimp only [F]
      rw [← horizontal]
      exact norm_integral_le_integral_norm _
    have hi := (fromKernel (s := (c : ℂ)) (f := f) (absoluteLaplace f c hf)).2
    rw [Complex.ofReal_re] at hi hn
    rw [hn, hi, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
    exact ENNReal.ofReal_le_ofReal (hle.trans_eq he)
  · intro s hs
    subst c
    have h := triangle_integrable hc hf
    calc
      laplace F s = ∫ p, triangle s f p ∂halfLine.prod halfLine := by
        rw [integral_prod_symm _ h]
        exact integral_congr_ae (Eventually.of_forall fun t => (horizontal s f t).symm)
      _ = laplace f s / s := by
        rw [integral_prod _ h, laplace, ← integral_div]
        exact integral_congr_ae (hu.mono fun u h => (vertical hc f h).2.1)

end JointExpansions.AN16

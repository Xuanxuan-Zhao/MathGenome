import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.WienerAverage
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Filter Complex Set
open scoped Topology ComplexConjugate
namespace FourVolumeAnalysis.AN09
noncomputable section

private lemma recover (ν : ComplexMeasure ℝ) [IsFiniteMeasure ν.variation]
    (S : Set ℝ) (h : MeasurableSet S) :
    (∫ s in S, ν.rnDeriv ν.variation s ∂ν.variation) = ν S := by
  obtain ⟨a,b⟩ := (ComplexMeasure.absolutelyContinuous_ennreal_iff ν
    ν.variation.toENNRealVectorMeasure).mp ν.absolutelyContinuous
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re (ν.integrable_rnDeriv _).integrableOn]
    change (∫ s in S, ν.re.rnDeriv ν.variation s ∂ν.variation) = ν.re S
    rw [← withDensityᵥ_apply (ν.re.integrable_rnDeriv _) h,
      SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ a]
  · rw [← RCLike.im_eq_complex_im, ← integral_im (ν.integrable_rnDeriv _).integrableOn]
    change (∫ s in S, ν.im.rnDeriv ν.variation s ∂ν.variation) = ν.im S
    rw [← withDensityᵥ_apply (ν.im.integrable_rnDeriv _) h,
      SignedMeasure.withDensityᵥ_rnDeriv_eq _ _ b]

private def phase (x t : ℝ) := exp ((-(x : ℂ) * I) * t)

private lemma unitPhase (x t : ℝ) : ‖phase x t‖ = 1 := by
  simp [phase, norm_exp]

private def kernel (T x : ℝ) := (∫ t in Ioc 0 T, phase x t) / (T : ℂ)

private lemma bound {T : ℝ} (h : 0 < T) (x : ℝ) : ‖kernel T x‖ ≤ 1 := by
  rw [kernel, norm_div, norm_real, Real.norm_of_nonneg h.le, div_le_iff₀ h]
  simpa [Real.volume_real_Ioc, h.le] using
    (norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc 0 T)
      (f := phase x) (measure_Ioc_lt_top) (fun t _ => (unitPhase x t).le))

private lemma decay {x : ℝ} (h : x ≠ 0) :
    Tendsto (fun T => kernel T x) atTop (𝓝 0) := by
  let c := -(x : ℂ) * I
  have hc : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr h)) I_ne_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ?_ (tendsto_const_nhds (x := (1+1)/‖c‖) |>.div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  change ‖(∫ t in Ioc 0 T, exp (c * t)) / (T : ℂ)‖ ≤ _ / T
  rw [← intervalIntegral.integral_of_le hT.le, integral_exp_mul_complex hc,
    norm_div, norm_real, Real.norm_of_nonneg hT.le, norm_div]
  apply div_le_div_of_nonneg_right _ hT.le
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (norm_sub_le _ _).trans (add_le_add (unitPhase x T).le (unitPhase x 0).le)

private def weight (f : ℝ → ℂ) (z : ℝ × ℝ) := f z.1 * conj (f z.2)

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℂ}

omit [IsFiniteMeasure μ] in
private lemma weight_int (hf : Integrable f μ) :
    Integrable (weight f) (μ.prod μ) := by
  refine hf.mul_prod (g := fun x => conj (f x)) ?_
  exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

private lemma square (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℂ) (t : ℝ) :
    ((‖∫ s, exp (↑t * (-(s : ℂ) * I)) * f s ∂μ‖ ^ 2 : ℝ) : ℂ) =
      ∫ z, phase (z.1 - z.2) t * weight f z ∂μ.prod μ := by
  let g := fun s : ℝ => exp (↑t * (-(s : ℂ) * I)) * f s
  change ((‖∫ s, g s ∂μ‖ ^ 2 : ℝ) : ℂ) = _
  rw [← normSq_eq_norm_sq, ← mul_conj, ← integral_conj, ← integral_prod_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  simp only [g, phase, weight, map_mul, ← exp_conj, conj_ofReal, map_neg, conj_I, ofReal_sub]
  rw [mul_mul_mul_comm, ← exp_add]
  congr 2
  ring

private lemma joint (hf : Integrable f μ) (T : ℝ) :
    Integrable (Function.uncurry (fun t z => phase (z.1 - z.2) t * weight f z))
      ((volume.restrict (Ioc 0 T)).prod (μ.prod μ)) := by
  refine ((weight_int hf).comp_snd _).bdd_mul (c := 1)
    (f := fun p : ℝ × ℝ × ℝ => phase (p.2.1 - p.2.2) p.1) ?_ ?_
  · exact (show Continuous (fun p : ℝ × ℝ × ℝ =>
      phase (p.2.1 - p.2.2) p.1) by unfold phase; fun_prop).aestronglyMeasurable
  · exact Eventually.of_forall fun _ => (unitPhase _ _).le

private lemma mean_eq (hf : Integrable f μ) (T : ℝ) :
    (((∫ t in Ioc 0 T, ‖∫ s, exp (↑t * (-(s : ℂ) * I)) * f s ∂μ‖ ^ 2) / T : ℝ) : ℂ) =
      ∫ z, kernel T (z.1 - z.2) * weight f z ∂μ.prod μ := by
  rw [ofReal_div, ← integral_complex_ofReal]
  simp_rw [square μ f]
  rw [integral_integral_swap (joint hf T), ← integral_div]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  rw [integral_mul_const, kernel, div_mul_eq_mul_div]

private lemma offDiagonal (h : ∀ s : ℝ, μ {s} = 0) :
    ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
  apply (Measure.ae_prod_iff_ae_ae
    (show MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} from
      (measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr
  refine Eventually.of_forall fun x => ?_
  rw [ae_iff]
  simpa [eq_comm] using h x

private lemma limitMean (hf : Integrable f μ) (h : ∀ s : ℝ, μ {s} = 0) :
    Tendsto (fun T => ∫ z, kernel T (z.1 - z.2) * weight f z ∂μ.prod μ)
      atTop (𝓝 0) := by
  rw [← integral_zero (μ := μ.prod μ) (G := ℂ)]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖weight f z‖) ?_ ?_ (weight_int hf).norm ?_
  · refine Eventually.of_forall fun T => ?_
    have hi := ((joint hf T).integral_prod_right.div_const (T : ℂ)).aestronglyMeasurable
    simp only [Function.uncurry_apply_pair, integral_mul_const] at hi
    simpa only [kernel, div_mul_eq_mul_div] using hi
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    refine Eventually.of_forall fun z => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (bound hT _)
  · filter_upwards [offDiagonal h] with z hz
    simpa using (decay (sub_ne_zero.mpr hz)).mul_const (weight f z)

theorem wienerAverage : WienerAverageSpec := by
  intro ν _ h
  refine ⟨recover ν, ?_⟩
  have hf := ν.integrable_rnDeriv ν.variation
  have ht := limitMean hf h
  simp_rw [← mean_eq hf] at ht
  simpa only [Function.comp_def, ofReal_re, zero_re] using (continuous_re.tendsto _).comp ht

end
end FourVolumeAnalysis.AN09

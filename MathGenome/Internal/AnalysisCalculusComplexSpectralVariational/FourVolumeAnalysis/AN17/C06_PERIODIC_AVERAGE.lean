import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_PERIODIC_AVERAGE
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.IntervalSteps
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Set Filter
open scoped Topology
namespace FourVolumeAnalysis.AN17

private theorem intervalLimit {b : ℝ → ℝ} {M : ℝ} (hb : AEStronglyMeasurable b volume)
    (hM : ∀ᵐ x ∂volume, |b x| ≤ M) (hp : Function.Periodic b 1) (a c : ℝ) :
    Tendsto (fun ε : ℝ => ∫ x in Ioc a c, b (x / ε)) (𝓝[>] 0)
      (𝓝 ((∫ y in (0 : ℝ)..1, b y) * ∫ _x in Ioc a c, (1 : ℝ))) := by
  by_cases h : a ≤ c
  · rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr h),
      smul_eq_mul, mul_one, mul_comm, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (g := fun ε => 4 * ε * M) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε he
      rw [Real.dist_eq]
      exact periodicIntervalError b M hb hM hp a c ε h he
    · simpa using ((tendsto_const_nhds (x := (4 : ℝ))).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).mul
          (tendsto_const_nhds (x := M))
  · simp [Ioc_eq_empty_of_le (le_of_not_ge h)]

private theorem testError {μ : Measure ℝ} {f g s : ℝ → ℝ} {M : ℝ}
    (hf : AEStronglyMeasurable f μ) (hM : ∀ᵐ x ∂μ, ‖f x‖ ≤ M)
    (hg : Integrable g μ) (hs : Integrable s μ) :
    dist (∫ x, f x * g x ∂μ) (∫ x, f x * s x ∂μ) ≤ M * ∫ x, |g x - s x| ∂μ := by
  rw [dist_eq_norm, ← integral_sub (hg.bdd_mul hf hM) (hs.bdd_mul hf hM),
    ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae
    ((hg.bdd_mul hf hM).sub (hs.bdd_mul hf hM)).norm
    ((hg.sub hs).abs.const_mul M) ?_)
  filter_upwards [hM] with x hx
  simp only [← mul_sub, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (by simpa using hx) (abs_nonneg _)

private theorem averageIoc {b : ℝ → ℝ} {M : ℝ} (hb : AEStronglyMeasurable b volume)
    (hM : ∀ᵐ x ∂volume, |b x| ≤ M) (hp : Function.Periodic b 1)
    (l r : ℝ) (g : ℝ → ℝ) (hg : IntegrableOn g (Ioc l r)) :
    Tendsto (fun ε : ℝ => ∫ x in Ioc l r, b (x / ε) * g x) (𝓝[>] 0)
      (𝓝 ((∫ y in (0 : ℝ)..1, b y) * ∫ x in Ioc l r, g x)) := by
  let μ := volume.restrict (Ioc l r)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let m := ∫ y in (0 : ℝ)..1, b y
  have scaled (ε : ℝ) (he : 0 < ε) :
      AEStronglyMeasurable (fun x => b (x / ε)) μ ∧
      ∀ᵐ x ∂μ, ‖b (x / ε)‖ ≤ M := by
    have q : QuasiMeasurePreserving (fun x : ℝ => x / ε) volume volume := by
      simpa only [smul_eq_mul, div_eq_inv_mul] using
        Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero he.ne')
    exact ⟨(hb.comp_quasiMeasurePreserving q).restrict,
      ae_restrict_of_ae (q.ae (p := fun x => ‖b x‖ ≤ M) (by simpa using hM))⟩
  have prodInt (ε : ℝ) (he : 0 < ε) (s : ℝ → ℝ) (hs : Integrable s μ) :
      Integrable (fun x => b (x / ε) * s x) μ :=
    hs.bdd_mul (scaled ε he).1 (scaled ε he).2
  have steps (s : ℝ → ℝ)
      (hs : s ∈ Submodule.span ℝ {f : ℝ → ℝ | ∃ a c : ℝ, f = (Ioc a c).indicator (fun _ => (1 : ℝ))}) :
      Integrable s μ ∧ Tendsto (fun ε : ℝ => ∫ x, b (x / ε) * s x ∂μ)
        (𝓝[>] 0) (𝓝 (m * ∫ x, s x ∂μ)) := by
    induction hs using Submodule.span_induction with
    | mem s h =>
      obtain ⟨a,c,rfl⟩ := h
      refine ⟨(integrable_const _).indicator measurableSet_Ioc, ?_⟩
      have cut (ε x : ℝ) : b (x / ε) * (Ioc a c).indicator (fun _ => (1 : ℝ)) x =
          (Ioc a c).indicator (fun y => b (y / ε)) x := by
        by_cases h : x ∈ Ioc a c <;> simp [h]
      simp only [μ, cut, setIntegral_indicator measurableSet_Ioc,
        Ioc_inter_Ioc]
      exact intervalLimit hb hM hp _ _
    | zero => simp
    | add s t _ _ ih jh =>
      refine ⟨ih.1.add jh.1, ?_⟩
      simp only [Pi.add_apply, integral_add ih.1 jh.1, mul_add]
      apply (ih.2.add jh.2).congr'
      filter_upwards [self_mem_nhdsWithin] with ε he
      simp only [integral_add (prodInt ε he s ih.1) (prodInt ε he t jh.1)]
    | smul a s _ ih =>
      refine ⟨ih.1.smul a, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul]
      exact ih.2.const_mul a
  have hm : ‖m‖ ≤ M := by
    have h : ‖m‖ ≤ M * |(1 : ℝ) - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const_ae
        (hM.mono fun x hx _ => by simpa using hx)
    simpa using h
  have h0 := (norm_nonneg m).trans hm
  refine Metric.tendsto_nhds.mpr fun d hd => ?_
  have hd' : 0 < d / 3 := by positivity
  obtain ⟨s, hs, hi, ha⟩ := intervalStepsDense (Ioc l r) bddBelow_Ioc bddAbove_Ioc
    g hg (d / 3 / (M + 1)) (by positivity)
  have small : M * (∫ x, |g x - s x| ∂μ) < d / 3 := by
    have hx := (lt_div_iff₀ (by positivity : 0 < M + 1)).mp ha
    have hy : 0 ≤ ∫ x in Ioc l r, |g x - s x| := integral_nonneg fun _ => abs_nonneg _
    dsimp [μ]
    linarith
  have right := testError (μ := μ) (f := fun _ => m) aestronglyMeasurable_const
    (Eventually.of_forall fun _ => hm) hg hi
  rw [integral_const_mul, integral_const_mul, dist_comm] at right
  filter_upwards [self_mem_nhdsWithin, Metric.tendsto_nhds.mp (steps s hs).2 _ hd'] with ε he ht
  have left := testError (scaled ε he).1 (scaled ε he).2 hg hi
  exact lt_of_le_of_lt (dist_triangle _ _ _) (add_lt_add (left.trans_lt small)
    ((dist_triangle _ _ _).trans_lt (add_lt_add ht (right.trans_lt small))) |>.trans_le
      (by linarith))

theorem periodicAverage : Specs.periodicAverage := by
  rintro b M hb hM hp I hI ⟨l,hl⟩ ⟨r,hr⟩ g hg
  have sub : I ⊆ Ioc (l-1) r := fun x hx =>
    ⟨lt_of_lt_of_le (sub_lt_self _ zero_lt_one) (hl hx), hr hx⟩
  have hi : Integrable (I.indicator g) := (integrable_indicator_iff hI.measurableSet).mpr hg
  have h := averageIoc hb hM hp (l-1) r _ hi.integrableOn
  have cut (ε x : ℝ) : b (x / ε) * I.indicator g x =
      I.indicator (fun y => b (y / ε) * g y) x := by
    by_cases hx : x ∈ I <;> simp [hx]
  simpa only [cut, setIntegral_indicator hI.measurableSet, inter_eq_self_of_subset_right sub] using h

end FourVolumeAnalysis.AN17

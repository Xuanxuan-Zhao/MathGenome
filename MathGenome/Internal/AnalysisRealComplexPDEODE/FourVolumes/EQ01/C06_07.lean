import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Ehrling
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.IntervalNets
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.SupRepresentative
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace FourVolumes.EQ01
open Nets
universe u v w

theorem intervalCriterionInequality : Criterion.inequality.{u,v,w} := @ehrling
theorem intervalCriterionSufficient : Criterion.sufficient.{u} := intervalCompact

theorem intervalCriterionContinuousFamily : Criterion.continuousFamily.{u} := by
  intro T Z _ _ _ F hi hs
  obtain ⟨R, hR, hr⟩ := supRepresentative T F hs
  refine ⟨R, ?_, fun u => (hr u).1⟩
  have ht := (intervalCompact T ∞ F hi hs).totallyBounded.subset subset_closure
  have hu : TotallyBounded (univ : Set F) := by
    apply (totallyBounded_image_iff isometry_subtype_coe.isUniformInducing).mp
    simpa using ht
  apply isCompact_iff_totallyBounded_isComplete.mpr
  refine ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  simpa using hu.image hR.uniformContinuous

open private shiftCell intCell from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.IntervalNets
variable {T : {t : ℝ // 0 < t}} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

private lemma integralContinuous {a b : ℝ} (hp : p ≠ ∞) (ha : 0 ≤ a) (hb : b ≤ T.val) :
    Continuous (fun u : Lp Z p (Time.timeMeasure T) => ∫ t in Ioo a b, u t) := by
  let C := (volume.restrict (Ioo a b) : Measure ℝ) univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hC : C ≠ ∞ := by
    have h := ENNReal.toReal_mono hp (Fact.out : 1 ≤ p)
    simp at h
    exact (ENNReal.rpow_lt_top_of_nonneg (by simp; simpa using one_div_le_one_div_of_le zero_lt_one h)
      (measure_ne_top _ _)).ne
  suffices LipschitzWith C.toNNReal
      (fun u : Lp Z p (Time.timeMeasure T) => ∫ t in Ioo a b, u t) from this.continuous
  intro u v
  rw [ENNReal.coe_toNNReal hC, mul_comm, Lp.edist_def, edist_eq_enorm_sub,
    ← integral_sub (intCell u ha hb) (intCell v ha hb)]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hs := ((intCell u ha hb).sub (intCell v ha hb)).aestronglyMeasurable
  erw [← eLpNorm_one_eq_lintegral_enorm hs]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p) hs).trans ?_
  exact mul_le_mul_left (eLpNorm_mono_measure _
    (Measure.restrict_mono (Ioo_subset_Ioo ha hb) le_rfl)) _

open Translation Time

omit [NormedSpace ℝ Z] [CompleteSpace Z] in
private lemma compareShift {f g : ℝ → Z} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g)
    {h : ℝ} (hh : 0 < h) :
    eLpNorm (Translation.translationDifference f h) p (volume.restrict (Translation.translationInterval T h)) ≤
      (eLpNorm (f - g) p (Time.timeMeasure T) + eLpNorm (f - g) p (Time.timeMeasure T)) +
        eLpNorm (Translation.translationDifference g h) p (volume.restrict (Translation.translationInterval T h)) := by
  have he : Translation.translationDifference f h =
      ((f - g) ∘ (fun t => t+h) - (f - g)) + Translation.translationDifference g h := by
    ext t
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, Translation.translationDifference]
    abel
  rw [he]
  refine (eLpNorm_add_le (Fact.out : 1 ≤ p)).trans (add_le_add ?_ le_rfl)
  refine (eLpNorm_sub_le (Fact.out : 1 ≤ p)).trans (add_le_add ?_ ?_)
  · erw [eLpNorm_comp_measurePreserving (hf.sub hg).aestronglyMeasurable
      (shiftCell 0 (T.val - h) h)]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono
      (Ioo_subset_Ioo (by linarith) (by linarith)) le_rfl)
  · exact eLpNorm_mono_measure _ (Measure.restrict_mono
      (Ioo_subset_Ioo le_rfl (by linarith)) le_rfl)

omit [NormedSpace ℝ Z] [CompleteSpace Z] [Fact (1 ≤ p)] in
private lemma continuousShift (T : {t : ℝ // 0 < t}) (p : ℝ≥0∞) {g : ℝ → Z}
    (hg : Continuous g) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      eLpNorm (Translation.translationDifference g h) p (volume.restrict (Translation.translationInterval T h)) ≤ ε := by
  have ht := ENNReal.Tendsto.const_mul (a := Time.timeMeasure T univ ^ p.toReal⁻¹)
    (ENNReal.tendsto_ofReal (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)))
    (Or.inr (ENNReal.rpow_lt_top_of_nonneg (by positivity)
      (by unfold Time.timeMeasure Time.timeInterval; exact measure_ne_top _ _)).ne)
  rw [ENNReal.ofReal_zero, mul_zero] at ht
  obtain ⟨c, hc', hc⟩ := ((ENNReal.tendsto_nhds_zero.mp ht ε he).and self_mem_nhdsWithin).exists
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 T.val) hg.continuousOn) c hc
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)] with h hh hlt
  change 0 < h at hh
  change h < d at hlt
  have hm : Continuous (Translation.translationDifference g h) :=
    (hg.comp (continuous_id.add continuous_const)).sub hg
  refine (eLpNorm_le_of_ae_bound (C := c) hm.aestronglyMeasurable ?_).trans
    (le_trans ?_ hc')
  · filter_upwards [ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := T.val - h))] with t hmem
    obtain ⟨ha,hb⟩ := hmem
    rw [Translation.translationDifference, ← dist_eq_norm]
    exact (hd' (t+h) ⟨by linarith, by linarith⟩ t ⟨ha.le, by linarith⟩
      (by simpa [Real.dist_eq, abs_of_pos hh] using hlt)).le
  · apply mul_le_mul_left
    apply ENNReal.rpow_le_rpow _ (by positivity)
    exact Measure.restrict_mono (Ioo_subset_Ioo le_rfl (by linarith)) le_rfl univ

private lemma singleShift (hp : p ≠ ∞) (u : Lp Z p (Time.timeMeasure T)) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), translationNorm T p u h ≤ ε := by
  have h2 := ENNReal.half_pos he.ne'
  have h4 := ENNReal.half_pos h2.ne'
  letI : (Time.timeMeasure T).WeaklyRegular := by
    unfold Time.timeMeasure Time.timeInterval
    infer_instance
  obtain ⟨g,hg,_⟩ := (Lp.memLp u).exists_boundedContinuous_eLpNorm_sub_le hp h4.ne'
  filter_upwards [self_mem_nhdsWithin, continuousShift T p g.continuous h2] with h hh hx
  refine (compareShift (T := T) (p := p) (Lp.stronglyMeasurable u)
    g.continuous.stronglyMeasurable hh).trans ?_
  exact (add_le_add (add_le_add hg hg) hx).trans (by rw [ENNReal.add_halves, ENNReal.add_halves])

theorem intervalCriterionNecessary : Criterion.necessary.{u} := by
  intro T p inst Z _ _ _ F hp hF
  constructor
  · intro a b ha _ hb
    have h := hF.image (integralContinuous (Z := Z) hp ha.le hb.le)
    exact h.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono subset_closure) h.isClosed)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε he => ?_
  have h2 := ENNReal.half_pos he.ne'
  have h4 := ENNReal.half_pos h2.ne'
  obtain ⟨s,hs,cover⟩ := EMetric.totallyBounded_iff.mp hF.totallyBounded _ h4
  have hall : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ v ∈ s, translationNorm T p v h ≤ ε / 2 :=
    (eventually_all_finite hs).mpr fun v _ => singleShift hp v h2
  filter_upwards [self_mem_nhdsWithin, hall] with h hh hx
  refine iSup_le fun u => iSup_le fun hu => ?_
  obtain ⟨v,hv,huv⟩ := mem_iUnion₂.mp (cover (subset_closure hu))
  have hd := (Metric.mem_eball.mp huv).le
  rw [Lp.edist_def] at hd
  refine (compareShift (T := T) (p := p) (Lp.stronglyMeasurable u)
    (Lp.stronglyMeasurable v) hh).trans ?_
  exact (add_le_add (add_le_add hd hd) (hx v hv)).trans
    (by rw [ENNReal.add_halves, ENNReal.add_halves])

end FourVolumes.EQ01

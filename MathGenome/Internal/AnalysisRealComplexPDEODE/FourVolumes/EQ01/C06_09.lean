import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C06_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Primitive
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable section
namespace FourVolumes.EQ01
open Endpoint
open Translation
open private int_time primitive_inc primitive_weak from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Primitive
variable {T : {t : ℝ // 0 < t}} {h : ℝ} {p r : ℝ≥0∞}
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {u g : ℝ → Y}

local instance finiteTime : IsFiniteMeasure (timeMeasure T) where
  measure_univ_lt_top := by simp [timeMeasure, Time.timeMeasure, Time.timeInterval, Real.volume_Ioo]

private lemma diff (hh : 0 < h) (hu : Integrable u (timeMeasure T))
    (hg : Integrable g (timeMeasure T)) (hd : HasTimeDeriv T u g) :
    AEStronglyMeasurable (translationDifference u h) (volume.restrict (translationInterval T h)) ∧
    ∀ᵐ t ∂volume.restrict (translationInterval T h),
      ‖translationDifference u h t‖ₑ ≤ ∫⁻ s in Ioc t (t+h), ‖g s‖ₑ := by
  obtain ⟨c, he, _, hc, _⟩ := primitiveRepresentative T u g hu hg hd
  let U := fun t => c + ∫ s in (0 : ℝ)..t, g s
  have eq := (ae_restrict_iff' measurableSet_Ioo).mp
    (show ∀ᵐ t ∂volume.restrict (Ioo 0 T.val), u t = U t from he)
  have e : translationDifference u h =ᵐ[volume.restrict (translationInterval T h)]
      translationDifference U h := by
    apply (ae_restrict_iff' measurableSet_Ioo).mpr
    filter_upwards [eq, (measurePreserving_add_right volume h).quasiMeasurePreserving.ae eq]
      with t ht ht' hx
    obtain ⟨h1,h2⟩ := hx
    exact congrArg₂ (· - ·) (ht' ⟨by linarith, by linarith⟩) (ht ⟨h1, by linarith⟩)
  constructor
  · have C : ContinuousOn (translationDifference U h) (translationInterval T h) := by
      apply ContinuousOn.sub
      · apply hc.comp (f := fun t => t+h) (by fun_prop)
        rintro t ⟨a,b⟩
        exact ⟨by linarith, by linarith⟩
      · apply hc.mono
        rintro t ⟨a,b⟩
        exact ⟨a.le, by linarith⟩
    exact (C.aestronglyMeasurable measurableSet_Ioo).congr e.symm
  · filter_upwards [e, ae_restrict_mem (show MeasurableSet (translationInterval T h) from
      measurableSet_Ioo)] with t ht hx
    obtain ⟨a,b⟩ := hx
    rw [ht, translationDifference, show U (t+h) - U t = ∫ s in Ioc t (t+h), g s by
      dsimp [U]
      rw [add_sub_add_left_eq_sub]
      exact primitive_inc (int_time hg) t ⟨a.le, by linarith⟩ (t+h)
        ⟨by linarith, by linarith⟩ (by linarith)]
    exact enorm_integral_le_lintegral_enorm g

private lemma inside {t : ℝ} (ht : t ∈ translationInterval T h) :
    Ioc t (t+h) ⊆ Time.timeInterval T := by
  obtain ⟨a,b⟩ := ht
  rintro s ⟨c,d⟩
  exact ⟨a.trans c, by linarith⟩

omit [NormedSpace ℝ Y] [CompleteSpace Y] in
private lemma window (hg : Integrable g (timeMeasure T)) (h : ℝ) :
    (∫⁻ t in translationInterval T h, ∫⁻ s in Ioc t (t+h), ‖g s‖ₑ) ≤
      ENNReal.ofReal h * eLpNorm g 1 (timeMeasure T) := by
  let μ := volume.restrict (translationInterval T h)
  let F := fun t : ℝ => (Ioc t (t+h)).indicator (fun s => ‖g s‖ₑ)
  have hm : AEMeasurable (Function.uncurry F) (μ.prod (timeMeasure T)) := by
    exact hg.aestronglyMeasurable.enorm.comp_snd.indicator
      (s := {z : ℝ × ℝ | z.1 < z.2 ∧ z.2 ≤ z.1 + h})
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add_const _)))
  rw [eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ = ∫⁻ t, ∫⁻ s, F t s ∂timeMeasure T ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (show MeasurableSet (translationInterval T h) from
        measurableSet_Ioo)] with t ht
      simp only [F, lintegral_indicator measurableSet_Ioc, timeMeasure, Time.timeMeasure,
        Measure.restrict_restrict_of_subset (inside ht)]
    _ = _ := lintegral_lintegral_swap hm
    _ ≤ _ := by
      apply lintegral_mono
      intro s
      have E : (fun t => F t s) = (Ico (s-h) s).indicator (fun _ => ‖g s‖ₑ) := by
        ext1 t
        simp [F, indicator, and_comm]
      dsimp only
      rw [E, lintegral_indicator measurableSet_Ico, setLIntegral_const, mul_comm]
      apply mul_le_mul_left
      exact (Measure.restrict_apply_le _ _).trans (by simp [Real.volume_Ico])

private lemma finiteBound (hp : 1 ≤ p) (hf : p ≠ ∞) (hh : 0 < h)
    (hu : Integrable u (timeMeasure T)) (hg : Integrable g (timeMeasure T))
    (hd : HasTimeDeriv T u g) :
    shiftSize T p u h ≤ ENNReal.ofReal h ^ (1 / p.toReal) * eLpNorm g 1 (timeMeasure T) := by
  obtain ⟨hm, he⟩ := diff hh hu hg hd
  have hp' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hf hp
  have hq : 0 ≤ p.toReal - 1 := by linarith
  have hpos : 0 < p.toReal := by linarith
  let M := eLpNorm g 1 (timeMeasure T)
  have hM : M ≠ ∞ := (memLp_one_iff_integrable.mpr hg).ne
  rw [shiftSize, eLpNorm_eq_lintegral_rpow_enorm_toReal (zero_lt_one.trans_le hp).ne' hf hm]
  suffices H : (∫⁻ t in translationInterval T h, ‖translationDifference u h t‖ₑ ^ p.toReal)
      ≤ ENNReal.ofReal h * M ^ p.toReal by
    refine (ENNReal.rpow_le_rpow H (by positivity : 0 ≤ 1 / p.toReal)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hpos.ne', ENNReal.rpow_one]
  have split (x : ℝ≥0∞) : x ^ p.toReal = x * x ^ (p.toReal - 1) := by
    simpa using ENNReal.rpow_add_of_nonneg (x := x) 1 (p.toReal - 1) zero_le_one hq
  rw [split M, ← mul_assoc]
  refine le_trans ?_ (mul_le_mul_left (window hg h) (M ^ (p.toReal - 1)))
  rw [← lintegral_mul_const' _ _ (ENNReal.rpow_ne_top_of_nonneg hq hM)]
  apply lintegral_mono_ae
  filter_upwards [he, ae_restrict_mem (show MeasurableSet (translationInterval T h) from
    measurableSet_Ioo)] with t ht hx
  rw [split]
  refine mul_le_mul' ht (ENNReal.rpow_le_rpow (ht.trans ?_) hq)
  unfold M
  rw [eLpNorm_one_eq_lintegral_enorm hg.aestronglyMeasurable]
  exact lintegral_mono' (Measure.restrict_mono_set _ (inside hx)) le_rfl

private lemma infiniteBound (hr : 1 < r) (hh : 0 < h)
    (hu : Integrable u (timeMeasure T)) (hg : MemLp g r (timeMeasure T))
    (hd : HasTimeDeriv T u g) :
    shiftSize T ∞ u h ≤ ENNReal.ofReal h ^ (1 - 1 / r.toReal) * eLpNorm g r (timeMeasure T) := by
  obtain ⟨hm, he⟩ := diff hh hu (hg.integrable hr.le) hd
  rw [shiftSize, eLpNorm_exponent_top hm]
  apply eLpNormEssSup_le_of_ae_enorm_bound
  filter_upwards [he, ae_restrict_mem (show MeasurableSet (translationInterval T h) from
    measurableSet_Ioo)] with t ht hx
  have hμ : volume.restrict (Ioc t (t+h)) ≤ timeMeasure T :=
    Measure.restrict_mono_set _ (inside hx)
  have hs := hg.aestronglyMeasurable.mono_measure hμ
  refine ht.trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm hs, mul_comm]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hr.le hs).trans ?_
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc, add_sub_cancel_left,
    ENNReal.toReal_one, div_one]
  exact mul_le_mul_left (eLpNorm_mono_measure g hμ) _

theorem derivativeTranslationBounds : Endpoint.bounds := by
  intro T X Y _ _ _ _ _ _ J p r hp hr a
  have ha : 0 < a := by
    unfold a
    rcases hr with ⟨hf, _⟩ | ⟨rfl, h⟩
    · rw [ite_eq_right hf]
      exact one_div_pos.mpr (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hf)
    · rw [ite_eq_left rfl]
      by_cases ht : r = ∞
      · simp [ht]
      have ht' : 1 < r.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht).mpr h
      exact sub_pos.mpr ((div_lt_iff₀ (zero_lt_one.trans ht')).mpr (by simpa using ht'))
  suffices E : ∀ (u : ℝ → X) (g : ℝ → Y), MemLp u p (timeMeasure T) →
      MemLp g r (timeMeasure T) → HasTimeDeriv T (J ∘ u) g →
      ∀ h ∈ Ioo (0 : ℝ) T.val, shiftSize T p (J ∘ u) h ≤
        ENNReal.ofReal h ^ a * eLpNorm g r (timeMeasure T) by
    refine ⟨E, ?_⟩
    intro F M hM H
    have lim : Tendsto (fun h : ℝ => ENNReal.ofReal h ^ a) (𝓝[>] 0) (𝓝 0) := by
      have c := (ENNReal.continuous_rpow_const (y := a)).comp ENNReal.continuous_ofReal
      simpa [Function.comp_def, ENNReal.zero_rpow_of_pos ha] using
        (c.continuousWithinAt (s := Ioi (0 : ℝ)) (x := 0)).tendsto
    have lim' := ENNReal.Tendsto.mul lim (.inr hM) (tendsto_const_nhds (x := M)) (.inr (by simp))
    rw [zero_mul] at lim'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim'
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT T.property] with h hh
    refine iSup₂_le fun u hu => ?_
    obtain ⟨hu', g, hg, hd, hb⟩ := H u hu
    exact (E u g hu' hg hd h hh).trans (mul_le_mul_right hb _)
  intro u g hu hg hd h hh
  have hi := J.integrable_comp (hu.integrable hp)
  unfold a
  rcases hr with ⟨hf, rfl⟩ | ⟨rfl, hr⟩
  · rw [ite_eq_right hf]
    exact finiteBound hp hf hh.1 hi (memLp_one_iff_integrable.mp hg) hd
  · rw [ite_eq_left rfl]
    exact infiniteBound hr hh.1 hi hg hd

private lemma rampBounds (T : {t : ℝ // 0 < t}) (n : ℕ) :
    MemLp (ramp n) ∞ (timeMeasure T) ∧ eLpNorm (ramp n) ∞ (timeMeasure T) ≤ 1 ∧
      ∃ g, HasTimeDeriv T (ramp n) g ∧ MemLp g 1 (timeMeasure T) ∧
        eLpNorm g 1 (timeMeasure T) ≤ 1 := by
  have hm : AEStronglyMeasurable (ramp n) (timeMeasure T) :=
    (show Continuous (ramp n) by unfold ramp; fun_prop).aestronglyMeasurable
  have hb : ∀ᵐ t ∂timeMeasure T, ‖ramp n t‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Time.timeInterval T) from
      measurableSet_Ioo)] with t ht
    have := ht.1
    rw [ramp, Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (by positivity))]
    exact min_le_left _ _
  have hu := memLp_top_of_bound hm 1 hb
  refine ⟨hu, ?_, ?_⟩
  · rw [eLpNorm_exponent_top hm]
    simpa using eLpNormEssSup_le_of_ae_bound hb
  let g := (Ioc (0 : ℝ) (1 / n)).indicator (fun _ => (n : ℝ))
  have H : eLpNorm g 1 (timeMeasure T) ≤ 1 := by
    unfold g
    rw [eLpNorm_indicator_const measurableSet_Ioc.nullMeasurableSet
      one_ne_zero ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
    refine (mul_le_mul_right (Measure.restrict_apply_le (μ := volume) (Time.timeInterval T)
      (Ioc 0 (1 / (n : ℝ)))) _).trans ?_
    rw [Real.volume_Ioc, sub_zero, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_one.mpr (by
      by_cases hn : (n : ℝ) = 0
      · simp [hn]
      · rw [mul_one_div_cancel hn])
  have hg : MemLp g 1 (timeMeasure T) := H.trans_lt ENNReal.one_lt_top
  have hi := memLp_one_iff_integrable.mp hg
  refine ⟨g, ⟨IntegrableOn.locallyIntegrableOn (hu.integrable le_top),
    IntegrableOn.locallyIntegrableOn hi, ?_⟩, hg, H⟩
  intro η hη
  refine Eq.trans ?_ (primitive_weak (int_time hi) η hη)
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet (Time.timeInterval T) from
    measurableSet_Ioo)] with t ht
  have ht' : 0 ≤ t := ht.1.le
  congr 1
  unfold g ramp
  rw [intervalIntegral.integral_of_le ht', integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc, setIntegral_const,
    Real.volume_real_Ioc, max_self, sub_zero, max_eq_left (le_min (by positivity) ht'),
    smul_eq_mul, mul_comm _ (n : ℝ), mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
  by_cases hn : (n : ℝ) = 0
  · simp [hn]
  · rw [mul_one_div_cancel hn]

theorem rampFailure : Endpoint.failure := by
  intro T
  refine ⟨rampBounds T, ?_⟩
  intro lim
  obtain ⟨h, hh, hb⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT T.property)).and
    (lim.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1)))).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / h)
  have hn' := (div_lt_iff₀ hh.1).mp hn
  let D := translationDifference (ramp n) h
  let M := shiftSize T ∞ (ramp n) h
  have hM : M < 1 := lt_of_le_of_lt (le_iSup (fun k => shiftSize T ∞ (ramp k) h) n) hb
  have hc : Continuous D := by unfold D translationDifference ramp; fun_prop
  have E : (fun x => min ‖D x‖ₑ M) =ᵐ[volume.restrict (Icc 0 (T.val-h))]
      (fun x => ‖D x‖ₑ) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    have he : ∀ᵐ x ∂volume.restrict (Ioo 0 (T.val-h)), ‖D x‖ₑ ≤ M := by
      unfold M shiftSize
      rw [eLpNorm_exponent_top hc.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    exact he.mono fun x hx => min_eq_left hx
  have ht := sub_pos.mpr hh.2
  have hz := Measure.eqOn_Icc_of_ae_eq volume ht.ne E
    (hc.enorm.min continuous_const).continuousOn hc.enorm.continuousOn (left_mem_Icc.mpr ht.le)
  have hz' : ‖D 0‖ₑ ≤ M := min_eq_left_iff.mp hz
  have H : D 0 = 1 := by simp [D, translationDifference, ramp, min_eq_left hn'.le]
  rw [H, enorm_one] at hz'
  exact hM.not_ge hz'

end FourVolumes.EQ01

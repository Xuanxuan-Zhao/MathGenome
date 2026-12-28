import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_08
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D02_06
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.Semigroups.Stone Filter Topology MeasureTheory Set
namespace FourVolumeAnalysis.AN09
open WaveSpec SymmetricSpec DuhamelSpec D02_08Spec
universe u v
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L : Type v} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  (A : Operator ℂ H H) (h : selfAdjoint A) (B : Operator ℂ H H) (k : selfAdjoint B)
  (G F : H →L[ℂ] L) (c d : ℝ)

private theorem waveGroupRealization :
    ∃ U : UnitaryGroup H, StoneSpec.formula A U ∧
      ∀ t x, U.operators t x = waveEvolutionValue A h t x := by
  obtain ⟨⟨C⟩, hc⟩ := realizationLaws (realResolutionValue A h)
  have he (t : ℝ) : ((spectralGroup C).operators t).toLinearIsometry.toContinuousLinearMap =
      waveEvolutionValue A h t := (hc C).2.1 _ (waveSymbol_bounded t)
  exact ⟨spectralGroup C, ⟨_, realResolution_integral A h, he⟩,
    fun t x => DFunLike.congr_fun (he t) x⟩

omit [InnerProductSpace ℂ H] in
private theorem limitFromEnergy (w : ℝ → H) (f : ℝ → ℝ) (hf : Integrable f) (hnn : ∀ r, 0 ≤ f r)
    (bound : ∀ s t, s ≤ t → dist (w s) (w t) ≤ c * Real.sqrt (∫ r in s..t, f r))
    (plus : Bool) : ∃ y, Tendsto w (waveTimeValue plus) (𝓝 y) := by
  let p := fun t : ℝ => ∫ r in (0 : ℝ)..t, f r
  have hp : ∃ a, Tendsto p (waveTimeValue plus) (𝓝 a) := by
    cases plus
    · refine ⟨-(∫ r in Iic (0 : ℝ), f r), ?_⟩
      simpa only [waveTimeValue, Bool.false_eq_true, ite_false, p, intervalIntegral.integral_symm 0, neg_neg, id_eq] using
        (intervalIntegral_tendsto_integral_Iic 0 hf.integrableOn
          (tendsto_id : Tendsto (id : ℝ → ℝ) atBot atBot)).neg
    · change ∃ a, Tendsto p atTop (𝓝 a)
      exact ⟨_, intervalIntegral_tendsto_integral_Ioi 0 hf.integrableOn (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)⟩
  obtain ⟨a, ha⟩ := hp
  have : (waveTimeValue plus).NeBot := by cases plus <;> simp [waveTimeValue] <;> infer_instance
  have hb (s t : ℝ) (hst : s ≤ t) : dist (w s) (w t) ≤ c * Real.sqrt (dist (p s) (p t)) := by
    rw [dist_comm (p s), Real.dist_eq, show p t - p s = ∫ r in s..t, f r from
      sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact
        (intervalIntegral.integral_add_adjacent_intervals
          hf.intervalIntegrable hf.intervalIntegrable).symm)]
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hst (fun r _ => hnn r))]
    exact bound s t hst
  apply cauchy_map_iff_exists_tendsto.mp
  rw [cauchy_map_iff', tendsto_uniformity_iff_dist_tendsto_zero]
  have ht := ((ha.comp tendsto_fst).dist (ha.comp tendsto_snd)).sqrt.const_mul c
  rw [dist_self, Real.sqrt_zero, mul_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) ?_ ht
  rintro ⟨s,t⟩
  change dist (w s) (w t) ≤ c * Real.sqrt (dist (p s) (p t))
  rcases le_total s t with hst|hst
  · exact hb s t hst
  · rw [dist_comm, dist_comm (p s)]; exact hb t s hst

private theorem timeHolder (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ r, 0 ≤ f r) (hm : ∀ r, 0 ≤ g r) (s t : ℝ) :
    (∫ r in Ioc s t, f r * g r) ≤
      Real.sqrt (∫ r in Ioc s t, f r ^ 2) * Real.sqrt (∫ r in Ioc s t, g r ^ 2) := by
  let μ := volume.restrict (Ioc s t)
  have mem (a : ℝ → ℝ) (ha : Continuous a) : MemLp a (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    exact (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mpr
      (ha.pow 2).integrableOn_Ioc
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hn) (Eventually.of_forall hm) (mem f hf) (mem g hg)
  simpa only [Real.rpow_two, Real.sqrt_eq_rpow] using h

private theorem smoothExists (hc : 0 ≤ c) (hs : smooth A h G c) (ht : smooth B k F d)
    (hd : domainCondition B A (ContinuousLinearMap.id ℂ H)
      ((ContinuousLinearMap.adjoint G).comp F)) (plus : Bool) :
    ∃ W, HasOrdinaryWaveOperatorValue plus A h B k W := by
  obtain ⟨U, hu, eu⟩ := waveGroupRealization A h
  obtain ⟨V, hv, ev⟩ := waveGroupRealization B k
  let J := ContinuousLinearMap.id ℂ H
  let C := (ContinuousLinearMap.adjoint G).comp F
  apply waveExists_of_dense plus A h B k J univ (by simp)
  intro x _
  have dh := (duhamelForIdentification B A k h J C).2 hd V U hv hu x
  let w := orbit V U J x
  let f := fun r : ℝ => ‖F (V.operators (-r) x)‖
  have cf : Continuous f := (F.continuous.comp ((V.continuous_orbit x).comp continuous_neg)).norm
  have hf : Integrable (fun r => f r ^ 2) := by
    simp only [f, ev]; exact (ht x).1
  suffices ∃ y, Tendsto w (waveTimeValue plus) (𝓝 y) by
    have hw : w = fun t => waveEvolutionValue A h t (J (waveEvolutionValue B k (-t) x)) := by
      funext t
      simp only [w, orbit, eu, ev]
    rw [hw] at this
    exact this
  apply limitFromEnergy c w _ hf (fun r => sq_nonneg _) _ plus
  intro s t hst
  let y := w t - w s
  let g := fun r : ℝ => ‖G (U.operators (-r) y)‖
  have cg : Continuous g := (G.continuous.comp ((U.continuous_orbit y).comp continuous_neg)).norm
  have hg : Real.sqrt (∫ r in Ioc s t, g r ^ 2) ≤ c * ‖y‖ := by
    simp only [g, eu]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow]
    exact (setIntegral_le_integral (hs y).1 (Eventually.of_forall fun r => sq_nonneg _)).trans
      (hs y).2
  rw [dist_comm, dist_eq_norm, intervalIntegral.integral_of_le hst]
  change ‖y‖ ≤ c * Real.sqrt (∫ r in Ioc s t, f r ^ 2)
  by_cases hy : y = 0
  · rw [hy, norm_zero]; positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hy)
  have hi : IntegrableOn (orbit V U C x) (Ioc s t) := by
    apply Continuous.integrableOn_Ioc
    apply continuous_iff_continuousAt.mpr
    intro t
    exact U.tendsto_apply (t := id) tendsto_id
      (C.continuous.continuousAt.tendsto.comp
        (V.tendsto_apply (t := fun r => -r) (continuous_neg.tendsto t) tendsto_const_nhds))
  calc
    ‖y‖ * ‖y‖ = ‖inner ℂ y y‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
        (norm_nonneg _), sq]
    _ = ‖∫ r in Ioc s t, inner ℂ y (orbit V U C x r)‖ := by
      have he : y = Complex.I • ∫ r in Ioc s t, orbit V U C x r := by
        rw [← intervalIntegral.integral_of_le hst]; exact dh.1 s t
      rw [integral_inner hi, he, inner_smul_right, norm_mul, Complex.norm_I, one_mul]
    _ ≤ ∫ r in Ioc s t, g r * f r := by
      apply norm_integral_le_of_norm_le (cg.mul cf).integrableOn_Ioc
      refine Eventually.of_forall fun r => ?_
      unfold orbit C
      rw [← U.inner_move, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      exact norm_inner_le_norm _ _
    _ ≤ _ := (timeHolder g f cg cf (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) s t).trans
      ((mul_le_mul_of_nonneg_right hg (Real.sqrt_nonneg _)).trans_eq (by ring))

theorem completeWavesOfSmooth : D02_08Spec.statement.{u,v} := by
  intro H _ _ _ L _ _ _ A h B k G F c d _ hd hc hd' hs ht plus
  obtain ⟨W, hw⟩ := smoothExists A h B k G F c d hc hs ht hd plus
  have negSmooth : smooth A h (-G) c := by
    intro x
    simpa only [neg_apply, norm_neg] using hs x
  -- Conjugate the weak Duhamel identity and reverse the subtraction.
  have rev : domainCondition A B (ContinuousLinearMap.id ℂ H)
      ((ContinuousLinearMap.adjoint F).comp (-G)) := by
    apply (duhamelForIdentification A B h k _ _).1.mpr
    intro x y
    have he := congrArg (starRingEnd ℂ)
      ((duhamelForIdentification B A k h _ _).1.mp hd y x)
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, map_sub, inner_conj_symm] at he
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, neg_apply, inner_neg_right,
      ← he, neg_sub]
  obtain ⟨V, hv⟩ := smoothExists B k A h F (-G) d c hd' ht negSmooth rev plus
  exact ⟨W, hw, (ordinaryWaveCriterion.2 plus A h B k W V hw hv).2.2.1⟩

end FourVolumeAnalysis.AN09

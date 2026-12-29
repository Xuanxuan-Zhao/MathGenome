import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.OrderTriangles
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.AtomDiagonal
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.CompactDensity
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D01_02
import Batteries.Tactic.OpenPrivate

open Set MeasureTheory
namespace FourVolumes.AN01
open private lower sections supportedMass from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.OrderTriangles

private theorem onSupport {ν : SignedMeasure ℝ} {a b : ℝ}
    (h : ν.totalVariation (Ioc a b)ᶜ = 0) :
    ∀ᵐ t ∂ν.variation, t ∈ Ioc a b := by
  rw [totalVariation_eq_variation] at h
  exact ae_iff.mpr h

private theorem splitIntegral (F : ℝ → ℝ) (a b : ℝ) (hab : a < b)
    (hF : BV F a b) (rF : RightContinuousOn F a b)
    (ν : SignedMeasure ℝ) (hν : ν.totalVariation (Ioc a b)ᶜ = 0) :
    (∫ᵛ t, F t ∂•ν) = F a * ν (Ioc a b) + ∫ᵛ t, dF F a b (Ioc a t) ∂•ν := by
  letI : IsFiniteMeasure ν.variation := by
    rw [← totalVariation_eq_variation]
    infer_instance
  have hi : ν.Integrable (fun t => dF F a b (Ioc a t)) := by
    rw [lower _ (dF_totalVariation_compl_Ioc F a b hab hF rF)]
    exact sections _ _ Iic (fun _ => measurableSet_Iic) (orderIndicators_integrable ν _).2
  have hc : ν.Integrable (fun _ => F a) := integrable_const _
  have he : F =ᵐ[ν.variation] (fun t => F a + dF F a b (Ioc a t)) := by
    filter_upwards [onSupport hν] with t ht
    rw [dF_Ioc F a b hab hF rF a t le_rfl ht.1 ht.2, add_sub_cancel]
  rw [VectorMeasure.integral_congr_ae he, VectorMeasure.integral_fun_add hc hi,
    VectorMeasure.integral_const, supportedMass ν hν measurableSet_Ioc MeasurableSet.univ
      (subset_univ _) inter_subset_right]
  rfl

theorem commonJumpCorrection :
    ∀ (F G : ℝ → ℝ) (a b : ℝ), a < b → BV F a b → BV G a b →
      RightContinuousOn F a b → RightContinuousOn G a b →
      Summable (fun x : Ioc a b => |jump F x * jump G x|) ∧
      (∫ᵛ t, F t ∂•(dF G a b)) + (∫ᵛ t, G t ∂•(dF F a b)) =
        F b * G b - F a * G a + ∑' x : Ioc a b, jump F x * jump G x := by
  intro F G a b hab hF hG rF rG
  have hf := dF_totalVariation_compl_Ioc F a b hab hF rF
  have hg := dF_totalVariation_compl_Ioc G a b hab hG rG
  obtain ⟨hs, _, hd⟩ := atomDiagonal (dF F a b) (dF G a b) a b
  have e (x : Ioc a b) : dF F a b {x.val} * dF G a b {x.val} = jump F x * jump G x := by
    rw [dF_singleton F a b hab hF rF _ x.property, dF_singleton G a b hab hG rG _ x.property]
  simp only [e] at hs hd
  refine ⟨hs, ?_⟩
  have ht := orderTriangles _ _ a b hf hg
  rw [← signedIntegral_indicator _ _ _ measurableSet_Ioc] at hd
  have de : (Ioc a b).indicator (fun t => dF F a b {t}) =ᵐ[(dF G a b).variation]
      (fun t => dF F a b {t}) := by
    filter_upwards [onSupport hg] with t ht
    exact indicator_of_mem ht _
  rw [VectorMeasure.integral_congr_ae de] at hd
  rw [splitIntegral F a b hab hF rF _ hg, splitIntegral G a b hab hG rG _ hf,
    add_add_add_comm, ht, hd.tsum_eq, dF_Ioc F a b hab hF rF a b le_rfl hab le_rfl,
    dF_Ioc G a b hab hG rG a b le_rfl hab le_rfl]
  ring

private theorem jump_zero_of_continuousOn {F : ℝ → ℝ} {a b x : ℝ}
    (h : ContinuousOn F (Icc a b)) (hx : x ∈ Ioc a b) : jump F x = 0 := by
  have hc : ContinuousWithinAt F (Iio x) x := by
    apply (h x ⟨hx.1.le, hx.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
    exact ⟨hy.1.le, hy.2.le.trans hx.2⟩
  rw [jump, leftLim_eq_of_tendsto hc, sub_self]

theorem commonJumpSum_zero :
    ∀ (F G : ℝ → ℝ) (a b : ℝ), ContinuousOn F (Icc a b) ∨ ContinuousOn G (Icc a b) →
      (∑' x : Ioc a b, jump F x * jump G x) = 0 := by
  intro F G a b hc
  refine (tsum_congr (g := fun _ => (0 : ℝ)) ?_).trans (by simp)
  intro x
  rcases hc with h | h
  · rw [jump_zero_of_continuousOn h x.property, zero_mul]
  · rw [jump_zero_of_continuousOn h x.property, mul_zero]

private theorem right_of_continuousOn {F : ℝ → ℝ} {a b : ℝ}
    (h : ContinuousOn F (Icc a b)) : RightContinuousOn F a b :=
  fun x hx => (h x ⟨hx.1, hx.2.le⟩).mono fun _ hy => ⟨hx.1.trans hy.1.le, hy.2⟩

theorem ac_integration_by_parts :
    ∀ (F G : ℝ → ℝ) (a b : ℝ), a < b → AC F a b → AC G a b →
      IntervalIntegrable (fun t => F t * deriv G t) volume a b ∧
      IntervalIntegrable (fun t => G t * deriv F t) volume a b ∧
      (∫ t in a..b, F t * deriv G t) + (∫ t in a..b, G t * deriv F t) =
        F b * G b - F a * G a := by
  intro F G a b hab hF hG
  obtain ⟨uF, bF⟩ := ac_regular hab hF
  obtain ⟨uG, bG⟩ := ac_regular hab hG
  have cF := uF.continuousOn
  have cG := uG.continuousOn
  have rF := right_of_continuousOn cF
  have rG := right_of_continuousOn cG
  obtain ⟨_, iF, pF⟩ := (D11.Ch12.AcFtc.ftc_real F hab).2.1.mp hF
  obtain ⟨_, iG, pG⟩ := (D11.Ch12.AcFtc.ftc_real G hab).2.1.mp hG
  have h := (commonJumpCorrection F G a b hab bF bG rF rG).2
  rw [commonJumpSum_zero F G a b (.inl cF), add_zero,
    (compactDensity G a b hab bG rG _ iG pG).2.2 F cF,
    (compactDensity F a b hab bF rF _ iF pF).2.2 G cG] at h
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 ?_,
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 ?_, h⟩
  · simpa only [mul_comm] using iG.mul_continuousOn cF isCompact_Icc
  · simpa only [mul_comm] using iF.mul_continuousOn cG isCompact_Icc

end FourVolumes.AN01

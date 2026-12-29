import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C04_07
import MathGenome.Internal.LinearPDE.P201.Heat.ClassicalCauchy

noncomputable section
open Set MeasureTheory P201Specs P201Specs.HeatCauchy
namespace FourVolumes.EQ01.C04_07
open Spec

theorem realDuhamel : realStatement := P201.Heat.classicalCauchy

private theorem integral_combine {α : Type} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : Integrable a μ) (hb : Integrable b μ) :
    (∫ x, combine (a x) (b x) ∂μ) = combine (∫ x, a x ∂μ) (∫ x, b x ∂μ) := by
  unfold combine
  have ha' : Integrable (fun x => (a x : ℂ)) μ := ha.ofReal
  have hb' : Integrable (fun x => (b x : ℂ)) μ := hb.ofReal
  rw [integral_add ha' (hb'.mul_const _), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal]

variable {n : ℕ}

private theorem evolution_combine (hn : 1 ≤ n) (g h : Datum n)
    {t : ℝ} (ht : 0 ≤ t) (x : Space n) :
    evolution t (fun y => combine (g y) (h y)) x =
      combine (action t g x) (action t h x) := by
  rcases ht.eq_or_lt with he | hp
  · simp [← he, evolution, action]
  have hi (a : Datum n) := (P201.Heat.boundedContinuousRecovery n hn a a.continuous
    ⟨‖a‖, a.norm_coe_le_norm⟩).1 t hp x
  simp only [evolution, action, ite_eq_right hp.ne', Gaussian.Spec.heatConvolution,
    Heat.heatConvolution, smul_eq_mul]
  rw [← integral_combine (hi g) (hi h)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [combine, Complex.real_smul, Complex.ofReal_mul, mul_add, mul_assoc]

open P201.Heat.CauchyProof in
private theorem time_integrable (hn : 1 ≤ n) {T t : ℝ} (ht : t ∈ Icc 0 T)
    (f : Forcing n) (hf : ContinuousOn f (Icc 0 T)) (x : Space n) :
    IntegrableOn (fun s => HeatCauchy.action (t-s) (value (f s)) x) (Ioc 0 t) := by
  have hT := ht.1.trans ht.2
  let g := fun s => (clampedForcing f hT s).val.1
  have hg : Continuous g :=
    (continuous_subtype_val.comp (clampedForcing_continuous f hT hf)).fst
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun s => ‖(f s).val.1‖) (Icc 0 T) from
      (continuous_subtype_val.comp_continuousOn hf).fst.norm)
  have hc : Continuous (fun s => gaussianAverage (t-s) (g s) x) :=
    (gaussianAverage_continuous_integrand g hg M (fun s =>
      hM ⟨_, (Set.projIcc 0 T hT s).property, rfl⟩)).comp
      (show Continuous (fun s : ℝ => ((x,t),s)) by fun_prop)
  apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
  apply ContinuousOn.integrableOn_Icc
  apply hc.continuousOn.congr
  intro s hs
  dsimp only [g]
  rw [clampedForcing_eq f hT ⟨hs.1, hs.2.trans ht.2⟩]
  exact action_dilated hn _ (sub_nonneg.mpr hs.2) x

theorem complexDuhamel : complexStatement := by
  intro n hn T hT g h f hf
  let a : Forcing n := fun s => (f s).1
  let b : Forcing n := fun s => (f s).2
  obtain ⟨hg, ug⟩ := P201.Heat.classicalCauchy n hn T hT g a hf.fst
  obtain ⟨hh, uh⟩ := P201.Heat.classicalCauchy n hn T hT h b hf.snd
  constructor
  · refine ⟨fun z => combine (cauchySolution g a z) (cauchySolution h b z), ?_⟩
    simpa [complexSolution, combine, a, b] using And.intro hg hh
  intro u hu z hz
  have ht := hz.2
  have htime :
      (∫ s in 0..z.2, evolution (z.2 - s)
        (fun y => combine (value (f s).1 y) (value (f s).2 y)) z.1) =
        combine (duhamel a z) (duhamel b z) := by
    unfold duhamel
    simp only [intervalIntegral.integral_of_le ht.1]
    rw [← integral_combine (time_integrable hn ht a hf.fst z.1)
      (time_integrable hn ht b hf.snd z.1)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    exact evolution_combine hn (a s).val.1 (b s).val.1 (sub_nonneg.mpr hs.2) z.1
  unfold formula
  rw [htime, evolution_combine hn g h ht.1]
  apply Complex.ext
  · simpa [combine, cauchySolution, freeEvolution] using ug _ hu.1 hz
  · simpa [combine, cauchySolution, freeEvolution] using uh _ hu.2 hz

end FourVolumes.EQ01.C04_07

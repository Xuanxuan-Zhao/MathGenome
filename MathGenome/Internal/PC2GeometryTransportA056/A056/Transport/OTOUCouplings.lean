import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTOUData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTOUCouplings
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGaussianKernel
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace A056.OT.OUCoupling
open OUCouplingSpec

variable {n : ℕ}

private abbrev base (μ : Law n) := μ.law.toMeasure.prod (stdGaussian (E n))

private theorem coordinates (μ : Law n) :
    MemLp Prod.fst 2 (base μ) ∧ MemLp Prod.snd 2 (base μ) := by
  have h : MemLp (id : E n → E n) 2 μ.law.toMeasure := by
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
    simpa using (euclideanMomentIff (p := 2) (by norm_num) μ.law).mp μ.2
  have g : MemLp (id : E n → E n) 2 (stdGaussian (E n)) := by
    apply (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr
    simpa [show (fun x : E n => x) = id from rfl] using GaussianKernel.secondMoment (0 : E n) 1
  exact ⟨h.comp_measurePreserving measurePreserving_fst,
    g.comp_measurePreserving measurePreserving_snd⟩

private theorem flowLaw (κ t : ℝ) (μ : Law n) :
    (ouFlow κ t μ.law).toMeasure = (base μ).map (ouMap κ t) :=
  ProbabilityMeasure.toMeasure_map (⟨base μ, inferInstance⟩ : ProbabilityMeasure (E n × E n)) (f := ouMap κ t)

theorem flowMoment : OUCouplingSpec.flowMoment := by
  intro n κ t μ
  apply (euclideanMomentIff (by norm_num) _).mpr
  rw [flowLaw, integrable_map_measure (by fun_prop)
    (OUData.measurable_map κ t).aemeasurable]
  have h : MemLp (ouMap κ t) 2 (base μ) :=
    ((coordinates μ).1.const_smul (Real.exp (-κ * t))).add
      ((coordinates μ).2.const_smul (Real.sqrt (ouVariance κ t)))
  simpa [Function.comp_def] using
    (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h

private theorem bound {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] {μ ν : Law n} (X Y : Ω → E n)
    (hx : Measurable X) (hy : Measurable Y)
    (ex : ρ.map X = μ.law.toMeasure) (ey : ρ.map Y = ν.law.toMeasure) :
    Wp μ ν ≤ lpNorm (X - Y) 2 ρ := by
  let F := fun z => (X z, Y z)
  have hm : Measurable F := hx.prodMk hy
  let π := ProbabilityMeasure.map (⟨ρ, inferInstance⟩ : ProbabilityMeasure Ω) F
  have he : π.toMeasure = ρ.map F := ProbabilityMeasure.toMeasure_map (⟨ρ, inferInstance⟩ : ProbabilityMeasure Ω) (f := F)
  have hc : π ∈ couplings μ.law ν.law := by
    apply mem_couplings_iff.mpr
    rw [he, Measure.map_map measurable_fst hm, Measure.map_map measurable_snd hm]
    exact ⟨ex, ey⟩
  refine (wp_le_coupling hc).trans (le_of_eq ?_)
  rw [he, MeasureTheory.integral_map hm.aemeasurable (f := fun z : E n × E n => dist z.1 z.2 ^ (2 : ℝ)) (by fun_prop),
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      (hx.sub hy).aestronglyMeasurable]
  simp [F, dist_eq_norm, one_div]

private theorem marginal (κ t : ℝ) (π : ProbabilityMeasure (E n × E n))
    (p : E n × E n → E n) (hp : Measurable p) {μ : Law n}
    (h : π.toMeasure.map p = μ.law.toMeasure) :
    (π.toMeasure.prod (stdGaussian (E n))).map (ouMap κ t ∘ Prod.map p id) =
      (ouFlow κ t μ.law).toMeasure := by
  rw [flowLaw, ← Measure.map_map (OUData.measurable_map κ t) (hp.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hp measurable_id, Measure.map_id, h]

theorem contraction : OUCouplingSpec.contraction := by
  intro n κ t _ _ μ ν μ' ν' e₁ e₂
  obtain ⟨π, hc, he⟩ := wp_attained μ ν
  obtain ⟨hx,hy⟩ := mem_couplings_iff.mp hc
  let ρ := π.toMeasure.prod (stdGaussian (E n))
  let D : E n × E n → E n := fun z => z.1 - z.2
  refine (bound ρ (μ := μ') (ν := ν') (ouMap κ t ∘ Prod.map Prod.fst id)
    (ouMap κ t ∘ Prod.map Prod.snd id)
    ((OUData.measurable_map κ t).comp (measurable_fst.prodMap measurable_id))
    ((OUData.measurable_map κ t).comp (measurable_snd.prodMap measurable_id))
    (by rw [e₁]; exact marginal κ t π _ measurable_fst (μ := μ) hx)
    (by rw [e₂]; exact marginal κ t π _ measurable_snd (μ := ν) hy)).trans (le_of_eq ?_)
  have e : (ouMap κ t ∘ Prod.map Prod.fst id) - (ouMap κ t ∘ Prod.map Prod.snd id) =
      Real.exp (-κ * t) • (D ∘ (Prod.fst : (E n × E n) × E n → _)) := by
    funext z
    simp [ouMap, D, smul_sub]
  have hd : AEStronglyMeasurable D π.toMeasure := (measurable_fst.sub measurable_snd).aestronglyMeasurable
  rw [e, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← toReal_eLpNorm, show ρ = π.toMeasure.prod (stdGaussian (E n)) from rfl, eLpNorm_comp_measurePreserving hd measurePreserving_fst, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hd, ← he]
  simp [D, dist_eq_norm, one_div]

private theorem regular {Z : Type} [MetricSpace Z] (f : ℝ → Z) (H : ℝ → ℝ)
    (hc : Continuous H) (hd : ContDiffOn ℝ 1 H (Ioi 0))
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ t → dist (f s) (f t) ≤ H t - H s) :
    (∀ a b : ℝ, 0 < a → a ≤ b → ∃ K, LipschitzOnWith K f (Icc a b)) ∧
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → Transport.AC f a b := by
  constructor
  · intro a b ha _
    obtain ⟨K,hK⟩ := (hd.mono (show Icc a b ⊆ Ioi 0 from
      fun _ hx => ha.trans_le hx.1)).exists_lipschitzOnWith one_ne_zero
        (convex_Icc a b) isCompact_Icc
    refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
    intro s hs t ht
    refine le_trans ?_ (lipschitzOnWith_iff_dist_le_mul.mp hK s hs t ht)
    rcases le_total s t with st | ts
    · rw [dist_comm (H s), Real.dist_eq]
      exact (h s t (ha.le.trans hs.1) st).trans (le_abs_self _)
    · rw [dist_comm (f s), Real.dist_eq]
      exact (h t s (ha.le.trans ht.1) ts).trans (le_abs_self _)
  intro a b ha hab
  have mono : MonotoneOn H (Ioi 0) := by
    intro s hs t _ st
    exact sub_nonneg.mp (dist_nonneg.trans (h s t (le_of_lt hs) st))
  have pos (x : ℝ) (hx : 0 < x) : 0 ≤ deriv H x := by
    rw [← derivWithin_of_mem_nhds (Ioi_mem_nhds hx)]
    exact mono.derivWithin_nonneg
  have diff (x : ℝ) (hx : 0 < x) : HasDerivAt H (deriv H x) x :=
    ((hd.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg
    (hc.continuousOn : ContinuousOn H (Icc a b))
    (g' := deriv H) (fun x hx => diff x (ha.trans_lt hx.1))
    (fun x hx => pos x (ha.trans_lt hx.1))
  refine ⟨deriv H, memLp_one_iff_integrable.mpr (hi.mono_set Ioo_subset_Ioc_self),
    ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    exact pos x (ha.trans_lt hx.1)
  intro s hs t ht st
  have hs0 := ha.trans hs.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le st hc.continuousOn
    (fun x hx => diff x (hs0.trans_lt hx.1))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le st).mpr
      (hi.mono_set (Ioc_subset_Ioc hs.1 ht.2)))]
  exact h s t hs0 st

private theorem variance_pos {κ t : ℝ} (hk : 0 ≤ κ) (ht : 0 < t) :
    0 < ouVariance κ t := by
  unfold ouVariance
  split
  · positivity
  next h =>
    have hk' := lt_of_le_of_ne hk (Ne.symm h)
    exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr
      (mul_neg_of_neg_of_pos (by nlinarith) ht))) hk'

private theorem variance_mono {κ : ℝ} (hk : 0 ≤ κ) : Monotone (ouVariance κ) := by
  intro s t st
  unfold ouVariance
  split
  · linarith
  · exact div_le_div_of_nonneg_right (sub_le_sub_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left st (by linarith))) _) hk

theorem timeRegularity : OUCouplingSpec.timeRegularity := by
  intro n κ hk μ f hf m hm
  let A := lpNorm Prod.fst 2 (base μ)
  let B := lpNorm Prod.snd 2 (base μ)
  let H := fun t => Real.sqrt (ouVariance κ t) * B - Real.exp (-κ * t) * A
  have hq : ContDiff ℝ 1 (ouVariance κ) := by
    by_cases h : κ = 0
    · simp only [ouVariance, h, if_true, show ouVariance 0 = fun t => 2 * t by
        funext t; simp [ouVariance]]
      fun_prop
    · rw [show ouVariance κ = fun t => (1 - Real.exp (-2 * κ * t)) / κ by
        funext t; simp [ouVariance, h]]
      fun_prop
  apply regular f H
  · exact (hq.continuous.sqrt.mul continuous_const).sub (by fun_prop)
  · exact ((hq.contDiffOn.sqrt (fun x hx => (variance_pos hk hx).ne')).mul
      contDiffOn_const).sub (by fun_prop)
  intro s t hs st
  change m.dist (f s) (f t) ≤ _
  rw [hm]
  refine (bound (base μ) (μ := f s) (ν := f t) (ouMap κ s) (ouMap κ t)
    (OUData.measurable_map κ s) (OUData.measurable_map κ t)
    (by rw [hf s hs, flowLaw]) (by rw [hf t (hs.trans st), flowLaw])).trans ?_
  let c := Real.exp (-κ * s) - Real.exp (-κ * t)
  let d := Real.sqrt (ouVariance κ s) - Real.sqrt (ouVariance κ t)
  have hc : 0 ≤ c := sub_nonneg.mpr (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left st (neg_nonpos.mpr hk)))
  have hd : d ≤ 0 := sub_nonpos.mpr (Real.sqrt_le_sqrt (variance_mono hk st))
  have e : ouMap (n := n) κ s - ouMap κ t =
      c • (Prod.fst : E n × E n → E n) + d • Prod.snd := by
    funext z
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ouMap, c, d, sub_smul]
    abel
  rw [e]
  refine (lpNorm_add_le ((coordinates μ).1.const_smul c) (by norm_num)).trans ?_
  rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnnorm, coe_nnnorm,
    Real.norm_of_nonneg hc, Real.norm_eq_abs, abs_of_nonpos hd]
  change c * A + -d * B ≤ H t - H s
  unfold H c d
  exact le_of_eq (by ring)

end A056.OT.OUCoupling

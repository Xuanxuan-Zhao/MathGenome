import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.PacketAveraging
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.FinitePacketOperator
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.Tiles
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Topology.Algebra.InfiniteSum.ConditionalInt

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.FinitePacketOperator
open Asymptotics Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal FourierTransform Topology

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

open Specs.FourierAN06.TimeFrequency

noncomputable section

def packetAverageB_conditional : PacketAverageBType :=
  Specs.FourierAN06.TimeFrequency.packetAverageB

def packetAverageMass_conditional : PacketAverageMassType :=
  Specs.FourierAN06.TimeFrequency.packetAverageMass

def packetAverageOutput_conditional : PacketAverageOutputType :=
  Specs.FourierAN06.TimeFrequency.packetAverageOutput

private theorem profileFourier_continuous (φ : SchwartzMap ℝ ℂ) :
    Continuous (𝓕 (φ : ℝ → ℂ)) := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 φ).continuous

private theorem packetAverageB_continuous (φ : SchwartzMap ℝ ℂ) :
    Continuous (packetAverageB φ) := by
  change Continuous (fun z => ∫ r in (1 / 2 : ℝ)..1, ‖𝓕 (φ : ℝ → ℂ) (r - 1 / 4 - z)‖ ^ 2)
  simp only [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  rw [show volume.restrict (Ioc (1 / 2 : ℝ) 1) = volume.restrict (Icc (1 / 2 : ℝ) 1)
    from Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact continuous_parametric_integral_of_continuous
    (f := fun z r => ‖𝓕 (φ : ℝ → ℂ) (r - 1 / 4 - z)‖ ^ 2)
    (by
      change Continuous (fun a : ℝ × ℝ => ‖𝓕 (φ : ℝ → ℂ) (a.2 - 1 / 4 - a.1)‖ ^ 2)
      exact ((profileFourier_continuous φ).comp (by fun_prop)).norm.pow 2) isCompact_Icc

private theorem packetAverageB_nonneg (φ : SchwartzMap ℝ ℂ) (z : ℝ) :
    0 ≤ packetAverageB φ z :=
  intervalIntegral.integral_nonneg_of_forall (by norm_num) fun _ => sq_nonneg _

private theorem packetAverageB_support (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ) :
    tsupport (packetAverageB φ) ⊆ Icc (1 / 8) (7 / 8) := by
  apply closure_minimal _ isClosed_Icc
  intro z hz
  by_contra hz'
  apply hz
  unfold packetAverageB
  rw [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  have hn : r - 1 / 4 - z ∉ Ioo (-(1 / 8 : ℝ)) (1 / 8) := by
    intro ht
    apply hz'
    exact ⟨by linarith [hr.1, ht.2], by linarith [hr.2, ht.1]⟩
  rw [image_eq_zero_of_notMem_tsupport (fun h => hn (hφ.2 h)), norm_zero, zero_pow]
  norm_num

private theorem packetAverageB_exists_pos (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ) :
    ∃ z, 0 < packetAverageB φ z := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ, 𝓕 (φ : ℝ → ℂ) ξ ≠ 0 := by
    by_contra! h
    apply hφ.1
    have he : 𝓕 φ = 0 := by
      ext ξ
      rw [SchwartzMap.fourier_coe]
      exact h ξ
    simpa using congrArg (fun g : SchwartzMap ℝ ℂ => 𝓕⁻ g) he
  refine ⟨1 / 2 - ξ, intervalIntegral.integral_pos (by norm_num) ?_ (fun _ _ => sq_nonneg _) ?_⟩
  · exact ((profileFourier_continuous φ).comp (by fun_prop)).norm.continuousOn.pow 2
  refine ⟨3 / 4, by constructor <;> norm_num, ?_⟩
  rw [show (3 / 4 : ℝ) - 1 / 4 - (1 / 2 - ξ) = ξ by ring]
  positivity

private theorem packetAverageB_div_continuous (φ : SchwartzMap ℝ ℂ) (hφ : AdmissibleProfile φ) :
    Continuous (fun t => packetAverageB φ t / t) := by
  apply continuous_iff_continuousAt.2
  intro t
  by_cases ht : t = 0
  · subst t
    apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)] with t ht
    have hzero : packetAverageB φ t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => (not_le_of_gt ht) (packetAverageB_support φ hφ hs).1)
    simp [hzero]
  · exact (packetAverageB_continuous φ).continuousAt.div continuousAt_id ht

theorem packetAverage_profile_conditional : PacketAverageProfile := by
  intro φ hφ
  have hs := packetAverageB_support φ hφ
  have hc := packetAverageB_div_continuous φ hφ
  have hk : HasCompactSupport (packetAverageB φ) := isCompact_Icc.of_isClosed_subset
    isClosed_closure hs
  have hi : Integrable (fun t => packetAverageB φ t / t) volume :=
    hc.integrable_of_hasCompactSupport (show HasCompactSupport (packetAverageB φ * fun t => t⁻¹)
      from hk.mul_right)
  refine ⟨packetAverageB_nonneg φ, hs, hi.integrableOn, ?_⟩
  obtain ⟨z, hz⟩ := packetAverageB_exists_pos φ hφ
  have hzmem := hs (subset_tsupport _ (show z ∈ support (packetAverageB φ) from hz.ne'))
  have hn (t : ℝ) (ht : t ∉ Ioi (0 : ℝ)) : packetAverageB φ t / t = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => ht ((by norm_num : (0 : ℝ) < 1 / 8).trans_le
      (hs h).1)), zero_div]
  rw [packetAverageMass, ← integral_indicator measurableSet_Ioi, indicator_eq_self.2 (fun t ht => not_not.mp (mt (hn t) ht))]
  refine integral_pos_of_integrable_nonneg_nonzero hc hi (fun t => ?_)
    (div_ne_zero hz.ne' ((by norm_num : (0 : ℝ) < 1 / 8).trans_le hzmem.1).ne')
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · exact div_nonneg (packetAverageB_nonneg φ t) ht.le
  · change 0 ≤ packetAverageB φ t / t
    rw [hn t ht]

theorem admissibleProfile_exists_conditional : AdmissibleProfileExists := by
  let bump : ContDiffBump (0 : ℝ) := ⟨1 / 32, 1 / 16, by norm_num, by norm_num⟩
  let g : ℝ → ℂ := Complex.ofRealCLM ∘ bump
  have hsupport : support g = support (bump : ℝ → ℝ) := by
    ext x
    simp [g, Function.mem_support]
  have hts : tsupport g = Metric.closedBall 0 (1 / 16) := by
    rw [tsupport, hsupport, ← tsupport, bump.tsupport_eq]
  have hg : HasCompactSupport g := by
    rw [HasCompactSupport, hts]
    exact isCompact_closedBall _ _
  let ψ := hg.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bump.contDiff)
  let φ := 𝓕⁻ ψ
  have hψ : 𝓕 φ = ψ := FourierTransform.fourier_fourierInv_eq ψ
  have hone : ψ 0 = 1 := by
    change (↑(bump 0) : ℂ) = 1
    rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)]
    norm_num
  refine ⟨φ, (fun h => ?_), ?_⟩
  · rw [h, show 𝓕 (0 : SchwartzMap ℝ ℂ) = 0 by simp] at hψ
    simp [← hψ] at hone
  · rw [← SchwartzMap.fourier_coe, hψ]
    change tsupport g ⊆ _
    rw [hts]
    intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Averaging over any positive integral number of periods preserves the unit average. -/
private theorem integral_periodic_comp_int {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} (hg : Periodic g 1)
    (hgi : ∀ a b, IntervalIntegrable g volume a b) (k : ℤ) (hk : 0 < k) (c : ℝ) :
    (∫ v in (0 : ℝ)..1, g ((k : ℝ) * v + c)) = ∫ v in (0 : ℝ)..1, g v := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [intervalIntegral.integral_comp_mul_add g hk', mul_zero, zero_add, mul_one, add_comm _ c]
  have h := hg.intervalIntegral_add_zsmul_eq k c hgi
  rw [zsmul_eq_mul, mul_one] at h
  rw [h, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, inv_mul_cancel₀ hk', one_smul]
  simpa using hg.intervalIntegral_add_eq c 0

private def frequencyWindow (φ : SchwartzMap ℝ ℂ) (z r : ℝ) : ℝ :=
  (Ici (1 / 2 : ℝ)).indicator (fun s => ‖𝓕 (φ : ℝ → ℂ) (s - 1 / 4 - z)‖ ^ 2) (Int.fract r)

private theorem frequencyWindow_periodic (φ : SchwartzMap ℝ ℂ) (z : ℝ) :
    Periodic (frequencyWindow φ z) 1 :=
  by
  intro r
  simp [frequencyWindow, Int.fract_add_one]


private theorem frequencyWindow_measurable (φ : SchwartzMap ℝ ℂ) :
    Measurable (uncurry (frequencyWindow φ)) := by
  have h : Measurable (fun v : ℝ × ℝ => Int.fract v.2 - 1 / 4 - v.1) :=
    (measurable_snd.fract.sub measurable_const).sub measurable_fst
  exact (Measurable.indicator (((profileFourier_continuous φ).measurable.comp h).norm.pow_const 2)
    (measurable_snd.fract measurableSet_Ici) :)

private theorem frequencyWindow_bound (φ : SchwartzMap ℝ ℂ) (z r : ℝ) :
    ‖frequencyWindow φ z r‖ ≤ (SchwartzMap.seminorm ℝ 0 0 (𝓕 φ)) ^ 2 := by
  unfold frequencyWindow
  by_cases h : Int.fract r ∈ Ici (1 / 2 : ℝ)
  · rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [← SchwartzMap.fourier_coe]
    exact pow_le_pow_left₀ (norm_nonneg _) ((𝓕 φ).norm_le_seminorm ℝ _) _
  · rw [indicator_of_notMem h, norm_zero]
    exact sq_nonneg _

private theorem frequencyWindow_integrable (φ : SchwartzMap ℝ ℂ) (z a b : ℝ) :
    IntervalIntegrable (frequencyWindow φ z) volume a b := by
  apply intervalIntegrable_iff.2
  refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono uIoc_subset_uIcc)
    isCompact_Icc.measure_lt_top) ?_ ((SchwartzMap.seminorm ℝ 0 0 (𝓕 φ)) ^ 2) ?_
  · exact ((frequencyWindow_measurable φ).comp measurable_prodMk_left).aestronglyMeasurable
  · exact Eventually.of_forall (frequencyWindow_bound φ z)

private theorem frequencyWindow_integral (φ : SchwartzMap ℝ ℂ) (z : ℝ) :
    (∫ r in (0 : ℝ)..1, frequencyWindow φ z r) = packetAverageB φ z := by
  let g : ℝ → ℝ := fun s => ‖𝓕 (φ : ℝ → ℂ) (s - 1 / 4 - z)‖ ^ 2
  simp only [packetAverageB, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  rw [← setIntegral_congr_set (f := frequencyWindow φ z)
    (Ioo_ae_eq_Ioc : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioc 0 1)]
  calc
    (∫ r in Ioo (0 : ℝ) 1, frequencyWindow φ z r) =
        ∫ r in Ioo (0 : ℝ) 1, (Ici (1 / 2 : ℝ)).indicator g r := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro r hr
      exact congrArg ((Ici (1 / 2 : ℝ)).indicator g)
        (Int.fract_eq_self.mpr ⟨hr.1.le, hr.2⟩)
    _ = ∫ r in Ioc (1 / 2 : ℝ) 1, g r := by
      rw [setIntegral_indicator measurableSet_Ici, show Ioo (0 : ℝ) 1 ∩ Ici (1 / 2) = Ico (1 / 2) 1 by
        ext r
        simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]
        constructor
        · exact fun h => ⟨h.2, h.1.2⟩
        · exact fun h => ⟨⟨(by norm_num : (0 : ℝ) < 1 / 2).trans_le h.1, h.2⟩, h.1⟩]
      exact setIntegral_congr_set Ico_ae_eq_Ioc

private theorem integral_frequencyWindow_at_scale (φ : SchwartzMap ℝ ℂ)
    {lo j : ℤ} (hj : lo ≤ j) (c z : ℝ) :
    (∫ v in (0 : ℝ)..1, frequencyWindow φ z ((2 : ℝ) ^ (j - lo) * v + c)) =
      packetAverageB φ z := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, j - lo = n := ⟨Int.toNat (j - lo), (Int.toNat_of_nonneg (sub_nonneg.mpr hj)).symm⟩
  rw [hn, zpow_natCast, ← frequencyWindow_integral]
  simpa using integral_periodic_comp_int (frequencyWindow_periodic φ z)
    (frequencyWindow_integrable φ z) ((2 ^ n : ℕ) : ℤ) (by positivity) c

/-- A probability average of a measurable family inherits a uniform finite \(L^p\) bound. -/
private theorem eLpNorm_probability_average {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] {p : ℝ} (hp : 1 < p) {K : ℝ≥0∞}
    (F : ℝ × Y → ℂ) (hF : Measurable F)
    (hK : ∀ᵐ y ∂ν, eLpNorm (fun x => F (x, y)) (ENNReal.ofReal p) volume ≤ K) :
    eLpNorm (fun x => ∫ y, F (x, y) ∂ν) (ENNReal.ofReal p) volume ≤ K := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpz : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpR : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hFr (x : ℝ) : Measurable (fun y => F (x, y)) := hF.comp measurable_prodMk_left
  have hFl (y : Y) : Measurable (fun x => F (x, y)) := hF.comp measurable_prodMk_right
  have hmeas : AEStronglyMeasurable (fun x => ∫ y, F (x, y) ∂ν) volume :=
    hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hLp (x : ℝ) : ‖∫ y, F (x, y) ∂ν‖ₑ ≤
      (∫⁻ y, ‖F (x, y)‖ₑ ^ p ∂ν) ^ p⁻¹ := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    simpa using ENNReal.lintegral_mul_le_Lp_mul_Lq ν
      (Real.HolderConjugate.conjExponent hp) (hFr x).enorm.aemeasurable
      (g := fun _ => 1) aemeasurable_const
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpz ENNReal.ofReal_ne_top hmeas, hpR, one_div]
  calc
    _ ≤ (∫⁻ x : ℝ, ∫⁻ y, ‖F (x, y)‖ₑ ^ p ∂ν) ^ p⁻¹ := by
      apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hp0.le)
      apply lintegral_mono
      intro x
      simpa [← ENNReal.rpow_mul, hp0.ne'] using ENNReal.rpow_le_rpow (hLp x) hp0.le
    _ = (∫⁻ y, ∫⁻ x : ℝ, ‖F (x, y)‖ₑ ^ p ∂volume ∂ν) ^ p⁻¹ := by
      rw [lintegral_lintegral_swap (hF.enorm.pow_const _).aemeasurable]
    _ ≤ (∫⁻ _ : Y, K ^ p ∂ν) ^ p⁻¹ := by
      apply ENNReal.rpow_le_rpow _ (inv_nonneg.mpr hp0.le)
      apply lintegral_mono_ae
      filter_upwards [hK] with y hy
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hpz ENNReal.ofReal_ne_top
        (hFl y).aestronglyMeasurable, hpR, one_div] at hy
      simpa [← ENNReal.rpow_mul, hp0.ne'] using ENNReal.rpow_le_rpow hy hp0.le
    _ = K := by simp [← ENNReal.rpow_mul, hp0.ne']

private theorem eLpNorm_pointwise_limit {p : ℝ≥0∞} {F : ℕ → ℝ → ℂ} {g : ℝ → ℂ} {K : ℝ≥0∞}
    (hF : ∀ n, Measurable (F n)) (hg : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x)))
    (hK : ∀ n, eLpNorm (F n) p volume ≤ K) :
    Measurable g ∧ eLpNorm g p volume ≤ K := by
  have hm : Measurable g := measurable_of_tendsto_metrizable (f := F) hF
    (tendsto_pi_nhds.mpr hg)
  refine ⟨hm, (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n => (hF n).aestronglyMeasurable)
    g hm.aestronglyMeasurable (Eventually.of_forall hg)).trans ?_⟩
  exact liminf_le_of_le (by isBoundedDefault) fun b hb =>
    let ⟨n, hn⟩ := hb.exists
    hn.trans (hK n)


private def phase (a : ℝ) : ℂ := Real.fourierChar a

private theorem phase_coe (a : ℝ) : (Real.fourierChar a : ℂ) = phase a := rfl

private theorem phase_exp (a : ℝ) :
    phase a = Complex.exp ((↑(2 * Real.pi * a) : ℂ) * Complex.I) :=
  Real.fourierChar_apply a

@[fun_prop] private theorem phase_continuous : Continuous phase :=
  continuous_subtype_val.comp Real.continuous_fourierChar

private theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp only [phase, AddChar.map_add_eq_mul, Circle.coe_mul]

private theorem phase_neg (a : ℝ) : phase (-a) = starRingEnd ℂ (phase a) := by
  simp only [phase, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

private theorem phase_norm (a : ℝ) : ‖phase a‖ = 1 :=
  Circle.norm_coe _

private theorem inverseFourier_apply (g : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ g x = ∫ η, phase (η * x) * g η := by
  rw [Real.fourierInv_eq]
  simp [phase, Circle.smul_def, smul_eq_mul, mul_comm]

private def schwartzDilation (f : SchwartzMap ℝ ℂ) (a : ℝ) (ha : a ≠ 0) : SchwartzMap ℝ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha)) f

@[simp] private theorem schwartzDilation_apply (f : SchwartzMap ℝ ℂ) (a : ℝ) (ha : a ≠ 0) (x : ℝ) :
    schwartzDilation f a ha x = f (a * x) := by
  simp [schwartzDilation, ContinuousLinearEquiv.unitsEquivAut_apply, mul_comm]

private def schwartzModulation (f : SchwartzMap ℝ ℂ) (c : ℝ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => phase (c * x)) f

@[simp] private theorem schwartzModulation_apply (f : SchwartzMap ℝ ℂ) (c x : ℝ) :
    schwartzModulation f c x = phase (c * x) * f x := by
  unfold schwartzModulation
  rw [SchwartzMap.smulLeftCLM_apply_apply]
  · rfl
  · simp only [phase_exp]
    exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

private def scaledWave (φ : SchwartzMap ℝ ℂ) (l : ℝ) (hl : 0 < l) (c : ℝ) : SchwartzMap ℝ ℂ :=
  schwartzModulation (schwartzDilation φ l⁻¹ (inv_ne_zero hl.ne')) c

@[simp] private theorem scaledWave_apply (φ : SchwartzMap ℝ ℂ) (l : ℝ) (hl : 0 < l) (c x : ℝ) :
    scaledWave φ l hl c x = phase (c * x) * φ (x / l) := by
  simp [scaledWave, div_eq_inv_mul]

private theorem fourier_scaledWave (φ : SchwartzMap ℝ ℂ) (l : ℝ) (hl : 0 < l) (c η : ℝ) :
    𝓕 (scaledWave φ l hl c : ℝ → ℂ) η = (l : ℂ) * 𝓕 (φ : ℝ → ℂ) (l * (η - c)) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  simp only [Circle.smul_def, phase_coe, smul_eq_mul, scaledWave_apply, ← mul_assoc, ← phase_add]
  let g : ℝ → ℂ := fun u => phase (-(u * (l * (η - c)))) * φ u
  simp_rw [mul_assoc _ l (η - c)]
  change _ = (l : ℂ) * (∫ y, g y)
  have h := Measure.integral_comp_mul_left g l⁻¹
  simp only [inv_inv, abs_of_pos hl, Complex.real_smul] at h
  rw [← h]
  apply integral_congr_ae
  filter_upwards with x
  change phase (-(x * η) + c * x) * φ (x / l) =
    phase (-(l⁻¹ * x * (l * (η - c)))) * φ (l⁻¹ * x)
  rw [div_eq_inv_mul]
  congr 2
  field_simp [hl.ne']
  ring

private def schwartzReflectConj (f : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  (schwartzDilation f (-1) (by norm_num)).postcompCLM Complex.conjCLE.toContinuousLinearMap

@[simp] private theorem schwartzReflectConj_apply (f : SchwartzMap ℝ ℂ) (t : ℝ) :
    schwartzReflectConj f t = starRingEnd ℂ (f (-t)) := by
  simp [schwartzReflectConj, SchwartzMap.postcompCLM_apply]

private theorem fourier_reflectConj (f : SchwartzMap ℝ ℂ) (η : ℝ) :
    𝓕 (schwartzReflectConj f : ℝ → ℂ) η = starRingEnd ℂ (𝓕 (f : ℝ → ℂ) η) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_conj]
  simp only [Circle.smul_def, phase_coe, smul_eq_mul, schwartzReflectConj_apply, map_mul,
    ← phase_neg, neg_neg]
  have h := Measure.integral_comp_mul_left (fun x => phase (x * η) * starRingEnd ℂ (f x)) (-1 : ℝ)
  simpa using h

private def complexConvolution (f g : SchwartzMap ℝ ℂ) : SchwartzMap ℝ ℂ :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) f g

private theorem complexConvolution_apply (f g : SchwartzMap ℝ ℂ) (x : ℝ) :
    complexConvolution f g x = ∫ y, f y * g (x - y) := by
  rw [complexConvolution, SchwartzMap.convolution_apply]
  rfl

private theorem fourier_complexConvolution (f g : SchwartzMap ℝ ℂ) (η : ℝ) :
    𝓕 (complexConvolution f g : ℝ → ℂ) η = 𝓕 (f : ℝ → ℂ) η * 𝓕 (g : ℝ → ℂ) η := by
  rw [complexConvolution, ← SchwartzMap.fourier_coe, SchwartzMap.fourier_convolution,
    SchwartzMap.pairing_apply_apply, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  rfl

private def centerContribution (φ f : SchwartzMap ℝ ℂ) (l c s x : ℝ) : ℂ :=
  (l⁻¹ : ℂ) * (∫ y, f y * starRingEnd ℂ (phase (c * (y - s)) * φ ((y - s) / l))) *
    (phase (c * (x - s)) * φ ((x - s) / l))

private theorem centerContribution_eq (φ f : SchwartzMap ℝ ℂ) (l : ℝ) (hl : 0 < l)
    (c s x : ℝ) :
    centerContribution φ f l c s x =
      (l⁻¹ : ℂ) * complexConvolution f (schwartzReflectConj (scaledWave φ l hl c)) s *
        scaledWave φ l hl c (x - s) := by
  simp only [centerContribution, complexConvolution_apply, schwartzReflectConj_apply,
    scaledWave_apply, neg_sub]

private theorem centerContribution_measurable (φ f : SchwartzMap ℝ ℂ) (l : ℝ) :
    Measurable (fun q : ℝ × ℝ × ℝ => centerContribution φ f l q.1 q.2.1 q.2.2) := by
  have hi : Measurable (fun q : (ℝ × ℝ × ℝ) × ℝ =>
    f q.2 * starRingEnd ℂ (phase (q.1.1 * (q.2 - q.1.2.1)) * φ ((q.2 - q.1.2.1) / l))) := by
    apply Continuous.measurable
    change Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ =>
      f q.2 * Complex.conjCLE (phase (q.1.1 * (q.2 - q.1.2.1)) * φ ((q.2 - q.1.2.1) / l)))
    fun_prop
  exact (measurable_const.mul hi.stronglyMeasurable.integral_prod_right'.measurable).mul
    (Continuous.measurable (by fun_prop))

private def schwartzCenterContribution (φ f : SchwartzMap ℝ ℂ) (l : ℝ) (hl : 0 < l)
    (c x : ℝ) : SchwartzMap ℝ ℂ :=
  let ψ := scaledWave φ l hl c
  (l⁻¹ : ℂ) • SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
    (complexConvolution f (schwartzReflectConj ψ))
    ((schwartzDilation ψ (-1) (by norm_num)).compSubConstCLM ℂ x)

private theorem schwartzCenterContribution_apply (φ f : SchwartzMap ℝ ℂ) (l : ℝ) (hl : 0 < l)
    (c x s : ℝ) : schwartzCenterContribution φ f l hl c x s = centerContribution φ f l c s x := by
  rw [centerContribution_eq φ f l hl]
  simp only [schwartzCenterContribution, smul_apply, SchwartzMap.pairing_apply_apply, 
    ContinuousLinearMap.mul_apply', SchwartzMap.compSubConstCLM_apply,
    schwartzDilation_apply, neg_one_mul, neg_sub, smul_eq_mul, mul_assoc]

private theorem centerContribution_integral (φ f : SchwartzMap ℝ ℂ) (l : ℝ) (hl : 0 < l)
    (c x : ℝ) :
    (l⁻¹ : ℂ) * (∫ s, centerContribution φ f l c s x) =
      ∫ η, phase (η * x) * (𝓕 (f : ℝ → ℂ) η *
        (↑(‖𝓕 (φ : ℝ → ℂ) (l * (η - c))‖ ^ 2) : ℂ)) := by
  let ψ := scaledWave φ l hl c
  let F := complexConvolution (complexConvolution f (schwartzReflectConj ψ)) ψ
  simp only [centerContribution_eq φ f l hl, mul_assoc, integral_const_mul, ← complexConvolution_apply]
  change (l : ℂ)⁻¹ * ((l : ℂ)⁻¹ * F x) = _
  rw [show F x = 𝓕⁻ (𝓕 (F : ℝ → ℂ)) x by
    rw [← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]]
  rw [inverseFourier_apply, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with η
  dsimp only [F]
  rw [fourier_complexConvolution, fourier_complexConvolution, fourier_reflectConj, fourier_scaledWave]
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [map_mul, Complex.conj_ofReal]
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  field_simp [hlc]


private theorem schwartzTranslate_summable (f : SchwartzMap ℝ ℂ) (K : Compacts ℝ) :
    Summable (fun n : ℤ =>
      ‖((⟨f, f.continuous⟩ : C(ℝ, ℂ)).comp (ContinuousMap.addRight n)).restrict K‖) :=
  summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
    ((isBigO_norm_restrict_cocompact ⟨f, f.continuous⟩ (by norm_num : (0 : ℝ) < 2)
      (f.isBigO_cocompact_rpow (-2)) K).comp_tendsto Int.tendsto_coe_cofinite)

private theorem schwartzTranslate_summable_norm (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    Summable (fun n : ℤ => ‖f (x + n)‖) := by
  let K : Compacts ℝ := ⟨{x}, isCompact_singleton⟩
  refine (schwartzTranslate_summable f K).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  exact ContinuousMap.norm_coe_le_norm
    (((⟨f, f.continuous⟩ : C(ℝ, ℂ)).comp (ContinuousMap.addRight n)).restrict K)
    (⟨x, rfl⟩ : K)

private theorem schwartzTranslate_continuous (f : SchwartzMap ℝ ℂ) :
    Continuous (fun x : ℝ => ∑' n : ℤ, f (x + n)) := by
  let g : ℤ → C(ℝ, ℂ) := fun n => (⟨f, f.continuous⟩ : C(ℝ, ℂ)).comp (ContinuousMap.addRight n)
  have hg : Summable g := ContinuousMap.summable_of_locally_summable_norm
    (schwartzTranslate_summable f)
  have he (x : ℝ) : (∑' n : ℤ, g n) x = ∑' n : ℤ, f (x + n) :=
    (ContinuousMap.tsum_apply hg x).symm
  simpa only [← he] using (∑' n : ℤ, g n).continuous

private theorem schwartzTranslate_periodic (f : SchwartzMap ℝ ℂ) :
    Periodic (fun x : ℝ => ∑' n : ℤ, f (x + n)) 1 := by
  intro x
  calc
    (∑' n : ℤ, f (x + 1 + n)) = ∑' n : ℤ, f (x + ((Equiv.addRight (1 : ℤ)) n : ℤ)) := by
      apply tsum_congr
      intro n
      change f (x + 1 + (n : ℝ)) = f (x + ((n + 1 : ℤ) : ℝ))
      push_cast
      congr 1
      ring
    _ = _ := (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => f (x + n))

private theorem schwartzTranslate_integral (f : SchwartzMap ℝ ℂ) :
    (∫ x in (0 : ℝ)..1, ∑' n : ℤ, f (x + n)) = ∫ x, f x := by
  let g : ℤ → C(ℝ, ℂ) := fun n => (⟨f, f.continuous⟩ : C(ℝ, ℂ)).comp (ContinuousMap.addRight n)
  change (∫ x in (0 : ℝ)..1, ∑' n : ℤ, g n x) = _
  rw [← intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm (f := g)
    (schwartzTranslate_summable f _)]
  exact f.integrable.hasSum_intervalIntegral_comp_add_int.tsum_eq

private theorem centerContribution_average (φ f : SchwartzMap ℝ ℂ) {j hi : ℤ}
    (hj : j ≤ hi) (c x : ℝ) :
    (∫ u in (0 : ℝ)..1, ∑' m : ℤ, centerContribution φ f ((2 : ℝ) ^ j) c
      ((2 : ℝ) ^ j * ((2 : ℝ) ^ (hi - j) * u + 1 / 2 + m)) x) =
      ∫ η, phase (η * x) * (𝓕 (f : ℝ → ℂ) η *
        (↑(‖𝓕 (φ : ℝ → ℂ) ((2 : ℝ) ^ j * (η - c))‖ ^ 2) : ℂ)) := by
  let l : ℝ := (2 : ℝ) ^ j
  have hl : 0 < l := zpow_pos (by norm_num) _
  let g := schwartzDilation (schwartzCenterContribution φ f l hl c x) l hl.ne'
  have hg (u : ℝ) : g u = centerContribution φ f l c (l * u) x := by
    rw [schwartzDilation_apply, schwartzCenterContribution_apply]
  change (∫ u in (0 : ℝ)..1, ∑' m : ℤ, centerContribution φ f l c
    (l * ((2 : ℝ) ^ (hi - j) * u + 1 / 2 + m)) x) = _
  simp_rw [← hg]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, hi - j = n :=
    ⟨Int.toNat (hi - j), (Int.toNat_of_nonneg (sub_nonneg.mpr hj)).symm⟩
  rw [hn, zpow_natCast]
  have hav := integral_periodic_comp_int (schwartzTranslate_periodic g)
    (fun a b => (schwartzTranslate_continuous g).intervalIntegrable a b)
    ((2 ^ n : ℕ) : ℤ) (by positivity) (1 / 2)
  push_cast at hav
  rw [hav, schwartzTranslate_integral]
  simp_rw [hg]
  rw [Measure.integral_comp_mul_left (fun s => centerContribution φ f l c s x),
    abs_of_pos (inv_pos.mpr hl), Complex.real_smul]
  simpa only [Complex.ofReal_inv] using centerContribution_integral φ f l hl c x


private abbrev dyadicLength (j : ℤ) : ℝ := (2 : ℝ) ^ j

private theorem dyadicLength_pos (j : ℤ) : 0 < dyadicLength j :=
  zpow_pos (by norm_num) _

private def latticeTile (j m k : ℤ) : Tile := ⟨(j, m), k⟩

private theorem latticeTile_freq_center (j m k : ℤ) :
    (latticeTile j m k).frequency.left.center = ((k : ℝ) + 1 / 4) / dyadicLength j := by
  change (((2 * k : ℤ) : ℝ) + 1 / 2) * (2 : ℝ) ^ (-j - 1) = _
  rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_neg]
  push_cast
  ring

private def activeFrequency (j : ℤ) (a : ℝ) : ℤ :=
  ⌊dyadicLength j * a⌋

private def activeUpper (j : ℤ) (a : ℝ) : Prop :=
  1 / 2 ≤ Int.fract (dyadicLength j * a)

private noncomputable instance (j : ℤ) (a : ℝ) : Decidable (activeUpper j a) :=
  inferInstanceAs (Decidable (1 / 2 ≤ Int.fract (dyadicLength j * a)))

private theorem measurableSet_activeUpper (j : ℤ) : MeasurableSet {a | activeUpper j a} :=
  measurableSet_le measurable_const ((measurable_const.mul measurable_id).fract)

private theorem latticeTile_upper_iff (j m k : ℤ) (a : ℝ) :
    a ∈ (latticeTile j m k).frequency.right.carrier ↔ k = activeFrequency j a ∧ activeUpper j a := by
  rw [DyadicInterval.right_carrier]
  change ((k : ℝ) + 1 / 2) * (2 : ℝ) ^ (-j) ≤ a ∧
    a < ((k : ℝ) + 1) * (2 : ℝ) ^ (-j) ↔ _
  have hl := dyadicLength_pos j
  rw [zpow_neg]
  change ((k : ℝ) + 1 / 2) / dyadicLength j ≤ a ∧
    a < ((k : ℝ) + 1) / dyadicLength j ↔ _
  rw [div_le_iff₀ hl, lt_div_iff₀ hl, mul_comm a]
  constructor
  · intro h
    have hk : ⌊dyadicLength j * a⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith [h.1], h.2⟩
    refine ⟨hk.symm, ?_⟩
    unfold activeUpper
    rw [Int.fract, hk]
    linarith [h.1]
  · rintro ⟨hk, hu⟩
    unfold activeFrequency at hk
    unfold activeUpper at hu
    rw [Int.fract, ← hk] at hu
    exact ⟨by linarith, Int.floor_eq_iff.mp hk.symm |>.2⟩

private def translatedInput (f : SchwartzMap ℝ ℂ) (v s : ℝ) : ℝ → ℂ :=
  fun y => phase (v * (y + s)) * f (y + s)

private theorem eLpNorm_phase_mul {p : ℝ≥0∞} {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f volume) {a : ℝ → ℝ} (ha : Measurable a) :
    eLpNorm (fun x => phase (a x) * f x) p volume = eLpNorm f p volume := by
  refine eLpNorm_congr_norm_ae ((phase_continuous.measurable.comp ha).aestronglyMeasurable.mul hf)
    hf (Eventually.of_forall fun x => ?_)
  rw [norm_mul, phase_norm, one_mul]

private theorem translatedInput_memLp (f : SchwartzMap ℝ ℂ) (v s : ℝ) (p : ℝ≥0∞) :
    MemLp (translatedInput f v s) p volume ∧
      eLpNorm (translatedInput f v s) p volume = eLpNorm (f : ℝ → ℂ) p volume := by
  have hm := (measurePreserving_add_right (volume : Measure ℝ) s)
  have hf := (f.memLp p volume).comp_measurePreserving hm
  have he : eLpNorm (translatedInput f v s) p volume = eLpNorm (f : ℝ → ℂ) p volume := by
    unfold translatedInput
    exact (eLpNorm_phase_mul (a := fun y => v * (y + s)) hf.aestronglyMeasurable
      (by fun_prop)).trans (eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable hm)
  exact ⟨he.trans_lt (f.memLp p volume).eLpNorm_lt_top, he⟩

private def shiftedPacketOutput (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    (P : Finset Tile) (v s x : ℝ) : ℂ :=
  phase (-(v * x)) * packetOutput P (fun y => N (y + s) + v) φ (translatedInput f v s) (x - s)

private theorem shiftedPacketOutput_bound (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    (hN : Measurable N) (P : Finset Tile) (v s : ℝ) (p : ℝ≥0∞) (K : ℝ≥0∞)
    (hK : ∀ (Q : Finset Tile) (M : ℝ → ℝ) (g : ℝ → ℂ), Measurable M → MemLp g p volume →
      MemLp (packetOutput Q M φ g) p volume ∧
        eLpNorm (packetOutput Q M φ g) p volume ≤ K * eLpNorm g p volume) :
    eLpNorm (shiftedPacketOutput φ f N P v s) p volume ≤ K * eLpNorm (f : ℝ → ℂ) p volume := by
  have hNs : Measurable (fun y => N (y + s) + v) := (hN.comp (by fun_prop)).add_const _
  obtain ⟨hg, hgn⟩ := translatedInput_memLp f v s p
  obtain ⟨hm, hb⟩ := hK P _ _ hNs hg
  have hs := measurePreserving_add_right (volume : Measure ℝ) (-s)
  have hms := hm.aestronglyMeasurable.comp_measurePreserving hs
  unfold shiftedPacketOutput
  simp only [sub_eq_add_neg]
  calc
    _ = eLpNorm (packetOutput P (fun y => N (y + s) + v) φ (translatedInput f v s) ∘
        (fun x => x + -s)) p volume :=
      eLpNorm_phase_mul (a := fun x => -(v * x)) hms (by fun_prop)
    _ = _ := eLpNorm_comp_measurePreserving hm.aestronglyMeasurable hs
    _ ≤ _ := hgn ▸ hb

private theorem phase_packet_term (φ f : SchwartzMap ℝ ℂ) (j m k : ℤ) (v s x : ℝ) :
    phase (-(v * x)) * coefficient φ (translatedInput f v s) (latticeTile j m k) *
      packet φ (latticeTile j m k) (x - s) =
      centerContribution φ f (dyadicLength j) (((k : ℝ) + 1 / 4) / dyadicLength j - v)
        (s + ((m : ℝ) + 1 / 2) * dyadicLength j) x := by
  let l := dyadicLength j
  let a : ℝ := ((k : ℝ) + 1 / 4) / l
  let b : ℝ := ((m : ℝ) + 1 / 2) * l
  have hl := dyadicLength_pos j
  have hpkt (y : ℝ) : packet φ (latticeTile j m k) y =
      (↑(l ^ (-(1 / 2 : ℝ))) : ℂ) * phase (a * y) * φ ((y - b) / l) := by
    unfold packet Specs.FourierAN06.TimeFrequency.packet
    rw [show (Specs.FourierAN06.TimeFrequency.Tile.frequency (latticeTile j m k)).left.center = a
      from latticeTile_freq_center j m k, phase_exp]
    change (↑(l ^ (-(1 / 2 : ℝ))) : ℂ) * _ * φ ((y - b) / l) = _
    congr 2
    push_cast
    ring
  simp only [coefficient, Specs.FourierAN06.TimeFrequency.coefficient, translatedInput, hpkt]
  rw [show (∫ y, phase (v * (y + s)) * f (y + s) *
      starRingEnd ℂ (↑(l ^ (-(1 / 2 : ℝ))) * phase (a * y) * φ ((y - b) / l))) =
      ∫ y, phase (v * y) * f y *
      starRingEnd ℂ (↑(l ^ (-(1 / 2 : ℝ))) * phase (a * (y - s)) * φ ((y - s - b) / l)) by
    let g : ℝ → ℂ := fun y => phase (v * y) * f y *
      starRingEnd ℂ (↑(l ^ (-(1 / 2 : ℝ))) * phase (a * (y - s)) * φ ((y - s - b) / l))
    simpa only [g, add_sub_cancel_right] using integral_add_right_eq_self (μ := volume) g s]
  unfold centerContribution
  change _ = (l⁻¹ : ℂ) * (∫ y, f y * starRingEnd ℂ
    (phase ((a - v) * (y - (s + b))) * φ ((y - (s + b)) / l))) *
    (phase ((a - v) * (x - (s + b))) * φ ((x - (s + b)) / l))
  simp only [← integral_const_mul, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  simp only [map_mul, Complex.conj_ofReal, ← phase_neg]
  have hnorm : ((↑(l ^ (-(1 / 2 : ℝ))) : ℂ) * ↑(l ^ (-(1 / 2 : ℝ)))) = (l⁻¹ : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add hl,
      show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Complex.ofReal_inv]
  -- The total phase is the same after translating the center and modulating the packet.
  calc
    _ = ((↑(l ^ (-(1 / 2 : ℝ))) : ℂ) * ↑(l ^ (-(1 / 2 : ℝ)))) *
        (f y * starRingEnd ℂ (φ ((y - (s + b)) / l)) * φ ((x - (s + b)) / l)) *
        phase (-(v * x) + (v * y) + -(a * (y - s)) + a * (x - s)) := by
      rw [show y - (s + b) = y - s - b by ring, show x - (s + b) = x - s - b by ring]
      simp only [phase_add]
      ring
    _ = _ := by
      rw [hnorm, show -(v * x) + (v * y) + -(a * (y - s)) + a * (x - s) =
        -((a - v) * (y - (s + b))) + (a - v) * (x - (s + b)) by ring, phase_add]
      ring


private def latticeEmbedding : (ℤ × ℤ × ℤ) ↪ Tile :=
  ⟨fun r => latticeTile r.1 r.2.1 r.2.2, by
    rintro ⟨j, m, k⟩ ⟨j', m', k'⟩ h
    change (⟨(j, m), k⟩ : Tile) = ⟨(j', m'), k'⟩ at h
    obtain ⟨hjm, hk⟩ := Tile.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjm
    subst k'
    rfl⟩

private def indexRange (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(n : ℤ)) (n : ℤ)

private def truncatedLattice (lo hi : ℤ) (n : ℕ) : Finset Tile :=
  (Finset.Icc lo hi ×ˢ (indexRange n ×ˢ indexRange n)).map latticeEmbedding

private def selectedCenterFrequency (j : ℤ) (a v : ℝ) : ℝ :=
  ((activeFrequency j a : ℝ) + 1 / 4) / dyadicLength j - v

private def latticeCenters (j : ℤ) (s : ℝ) (m : ℤ) : ℝ :=
  s + ((m : ℝ) + 1 / 2) * dyadicLength j

private theorem shiftedPacketOutput_truncated (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    (lo hi : ℤ) (n : ℕ) (v s x : ℝ) :
    shiftedPacketOutput φ f N (truncatedLattice lo hi n) v s x =
      ∑ j ∈ Finset.Icc lo hi,
        if activeUpper j (N x + v) ∧ activeFrequency j (N x + v) ∈ indexRange n then
          ∑ m ∈ indexRange n, centerContribution φ f (dyadicLength j)
            (selectedCenterFrequency j (N x + v) v) (latticeCenters j s m) x
        else 0 := by
  classical
  unfold shiftedPacketOutput packetOutput Specs.FourierAN06.TimeFrequency.packetOutput truncatedLattice
  rw [Finset.mul_sum, Finset.sum_map, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_product]
  simp only [sub_add_cancel]
  let a := N x + v
  let k := activeFrequency j a
  by_cases h : activeUpper j a ∧ k ∈ indexRange n
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Finset.sum_eq_single_of_mem k h.2]
    · change phase (-(v * x)) *
        ((latticeTile j m k).frequency.right.carrier.indicator (fun _ =>
          coefficient φ (translatedInput f v s) (latticeTile j m k) *
            packet φ (latticeTile j m k) (x - s)) a) = _
      rw [indicator_of_mem ((latticeTile_upper_iff j m k a).mpr ⟨rfl, h.1⟩), ← mul_assoc]
      exact phase_packet_term φ f j m k v s x
    · intro k' hk' hne
      change phase (-(v * x)) *
        ((latticeTile j m k').frequency.right.carrier.indicator (fun _ =>
          coefficient φ (translatedInput f v s) (latticeTile j m k') *
            packet φ (latticeTile j m k') (x - s)) a) = 0
      rw [indicator_of_notMem (fun hz => hne ((latticeTile_upper_iff j m k' a).mp hz).1),
        mul_zero]
  · rw [ite_eq_right h, Finset.sum_eq_zero]
    intro m hm
    apply Finset.sum_eq_zero
    intro k' hk'
    change phase (-(v * x)) *
      ((latticeTile j m k').frequency.right.carrier.indicator (fun _ =>
        coefficient φ (translatedInput f v s) (latticeTile j m k') *
          packet φ (latticeTile j m k') (x - s)) a) = 0
    rw [indicator_of_notMem (fun hz => by
      obtain ⟨he, hu⟩ := (latticeTile_upper_iff j m k' a).mp hz
      exact h ⟨hu, by simpa only [he] using hk'⟩), mul_zero]

private def latticeLevel (φ f : SchwartzMap ℝ ℂ) (j : ℤ) (a v s x : ℝ) : ℂ :=
  if activeUpper j a then
    ∑' m : ℤ, centerContribution φ f (dyadicLength j)
      (selectedCenterFrequency j a v) (latticeCenters j s m) x
  else 0

private def latticeOutput (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ) (lo hi : ℤ) (v s x : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc lo hi, latticeLevel φ f j (N x + v) v s x

set_option maxHeartbeats 600000 in
private theorem latticeLevel_measurable (φ f : SchwartzMap ℝ ℂ) (j : ℤ) :
    Measurable (fun q : ℝ × ℝ × ℝ × ℝ => latticeLevel φ f j q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  let F (m : ℤ) (q : ℝ × ℝ × ℝ × ℝ) := centerContribution φ f (dyadicLength j)
    (selectedCenterFrequency j q.1 q.2.1) (latticeCenters j q.2.2.1 m) q.2.2.2
  have hF (m : ℤ) : Measurable (F m) := by
    have hf : Measurable (fun q : ℝ × ℝ × ℝ × ℝ => activeFrequency j q.1) :=
      (measurable_fst.const_mul (dyadicLength j)).floor
    have h1 : Measurable (fun q : ℝ × ℝ × ℝ × ℝ => selectedCenterFrequency j q.1 q.2.1) :=
      (((measurable_of_countable (Int.cast : ℤ → ℝ)).comp hf).add_const (1 / 4)
        |>.div_const (dyadicLength j)).sub measurable_snd.fst
    have h2 : Measurable (fun q : ℝ × ℝ × ℝ × ℝ => latticeCenters j q.2.2.1 m) :=
      measurable_snd.snd.fst.add_const (((m : ℝ) + 1 / 2) * dyadicLength j)
    let args (q : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
      (selectedCenterFrequency j q.1 q.2.1, latticeCenters j q.2.2.1 m, q.2.2.2)
    have hargs : Measurable args := h1.prodMk (h2.prodMk measurable_snd.snd.snd)
    change Measurable ((fun q : ℝ × ℝ × ℝ => centerContribution φ f (dyadicLength j) q.1 q.2.1 q.2.2) ∘ args)
    exact (centerContribution_measurable φ f (dyadicLength j)).comp hargs
  change Measurable (fun q : ℝ × ℝ × ℝ × ℝ => if activeUpper j q.1 then ∑' m, F m q else 0)
  exact Measurable.ite (measurable_fst (measurableSet_activeUpper j))
    (Measurable.tsum hF) measurable_const

private theorem latticeOutput_measurable (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    (hN : Measurable N) (lo hi : ℤ) :
    Measurable (fun q : ℝ × ℝ × ℝ => latticeOutput φ f N lo hi q.1 q.2.1 q.2.2) := by
  apply Finset.measurable_fun_sum
  intro j hj
  exact (latticeLevel_measurable φ f j).comp
    (((hN.comp measurable_snd.snd).add measurable_fst).prodMk measurable_id)

private theorem shiftedPacketOutput_truncated_measurable (φ f : SchwartzMap ℝ ℂ)
    (N : ℝ → ℝ) (hN : Measurable N) (lo hi : ℤ) (n : ℕ) (v s : ℝ) :
    Measurable (shiftedPacketOutput φ f N (truncatedLattice lo hi n) v s) := by
  unfold shiftedPacketOutput
  have ha : Measurable (fun x => N x + v) := hN.add_const v
  apply (phase_continuous.measurable.comp (by fun_prop)).mul
  unfold packetOutput Specs.FourierAN06.TimeFrequency.packetOutput
  apply Finset.measurable_fun_sum
  intro P hP
  simp only [sub_add_cancel]
  have hsel : MeasurableSet {x | N x + v ∈ P.frequency.right.carrier} :=
    ha (DyadicInterval.measurableSet_carrier P.frequency.right)
  have hpacket : Measurable (fun x => packet φ P (x - s)) := by
    simp_rw [← packetSchwartz_apply]
    exact (packetSchwartz φ P).continuous.measurable.comp (measurable_id.sub_const s)
  exact Measurable.ite hsel (hpacket.const_mul _) measurable_const

private theorem latticeCenters_summable (φ f : SchwartzMap ℝ ℂ) (j : ℤ) (c s x : ℝ) :
    Summable (fun m : ℤ => ‖centerContribution φ f (dyadicLength j) c (latticeCenters j s m) x‖) := by
  let l := dyadicLength j
  have hl := dyadicLength_pos j
  let g := schwartzDilation (schwartzCenterContribution φ f l hl c x) l hl.ne'
  have hg (u : ℝ) : g u = centerContribution φ f l c (l * u) x := by
    rw [schwartzDilation_apply, schwartzCenterContribution_apply]
  refine (schwartzTranslate_summable_norm g (s / l + 1 / 2)).congr (fun m => ?_)
  rw [hg]
  congr 2
  unfold latticeCenters
  have he : l * (s / l) = s := mul_div_cancel₀ _ hl.ne'
  linarith only [he, show l * (s / l + 1 / 2 + (m : ℝ)) =
    l * (s / l) + ((m : ℝ) + 1 / 2) * l by ring]

private theorem tendsto_indexRange {g : ℤ → ℂ} (hg : Summable g) :
    Tendsto (fun n : ℕ => ∑ m ∈ indexRange n, g m) atTop (𝓝 (∑' m, g m)) := by
  apply SummationFilter.hasSum_symmetricIcc_iff.mp
  exact hg.hasSum.mono_left (SummationFilter.LeAtTop.le_atTop)

private theorem shiftedPacketOutput_tendsto (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    (lo hi : ℤ) (v s x : ℝ) :
    Tendsto (fun n => shiftedPacketOutput φ f N (truncatedLattice lo hi n) v s x) atTop
      (𝓝 (latticeOutput φ f N lo hi v s x)) := by
  simp_rw [shiftedPacketOutput_truncated]
  unfold latticeOutput
  apply tendsto_finsetSum
  intro j hj
  unfold latticeLevel
  let a := N x + v
  let k := activeFrequency j a
  by_cases h : activeUpper j a
  · rw [ite_eq_left h]
    refine Tendsto.congr' ?_ (tendsto_indexRange
      (latticeCenters_summable φ f j (selectedCenterFrequency j a v) s x).of_norm)
    filter_upwards [eventually_ge_atTop k.natAbs] with n hn
    have hk : k ∈ indexRange n := by
      rw [indexRange, Finset.mem_Icc, ← abs_le]
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hn
    rw [ite_eq_left ⟨h, hk⟩]
  · change Tendsto (fun n => if activeUpper j a ∧ k ∈ indexRange n then _ else 0) atTop
      (𝓝 (if activeUpper j a then _ else 0))
    simpa only [h, false_and, ↓reduceIte] using (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop))

private theorem latticeOutput_bound (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    (hN : Measurable N) (lo hi : ℤ) (v s : ℝ) (p : ℝ≥0∞) (K : ℝ≥0∞)
    (hK : ∀ (Q : Finset Tile) (M : ℝ → ℝ) (g : ℝ → ℂ), Measurable M → MemLp g p volume →
      MemLp (packetOutput Q M φ g) p volume ∧
        eLpNorm (packetOutput Q M φ g) p volume ≤ K * eLpNorm g p volume) :
    eLpNorm (latticeOutput φ f N lo hi v s) p volume ≤ K * eLpNorm (f : ℝ → ℂ) p volume :=
  (eLpNorm_pointwise_limit (shiftedPacketOutput_truncated_measurable φ f N hN lo hi · v s)
    (shiftedPacketOutput_tendsto φ f N lo hi v s)
    (fun n => shiftedPacketOutput_bound φ f N hN (truncatedLattice lo hi n) v s p K hK)).2


private abbrev unitVolume : Measure ℝ := volume.restrict (Ioc 0 1)

private instance : IsProbabilityMeasure unitVolume :=
  ⟨by simp [unitVolume, Real.volume_Ioc]⟩

/-- A Fourier multiplier evaluated at one output point, with its symbol held fixed. -/
private def multiplierAt (f : SchwartzMap ℝ ℂ) (m : ℝ → ℝ) (x : ℝ) : ℂ :=
  ∫ η, phase (η * x) * (𝓕 (f : ℝ → ℂ) η * (m η : ℂ))

private theorem multiplierAt_congr (f : SchwartzMap ℝ ℂ) {m m' : ℝ → ℝ} (h : m = m') (x : ℝ) :
    multiplierAt f m x = multiplierAt f m' x := congrArg (fun a => multiplierAt f a x) h

private theorem fourier_integrable (f : SchwartzMap ℝ ℂ) : Integrable (𝓕 (f : ℝ → ℂ)) volume := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 f).integrable

private theorem norm_multiplierIntegrand (f : SchwartzMap ℝ ℂ) (x η m : ℝ) :
    ‖phase (η * x) * (𝓕 (f : ℝ → ℂ) η * (m : ℂ))‖ = ‖𝓕 (f : ℝ → ℂ) η‖ * ‖m‖ := by
  simp only [norm_mul, phase_norm, Complex.norm_real, one_mul]

private theorem measurable_multiplierIntegrand {Y : Type*} [MeasurableSpace Y]
    (f : SchwartzMap ℝ ℂ) {x : Y → ℝ} (hx : Measurable x) {m : Y × ℝ → ℝ} (hm : Measurable m) :
    Measurable (fun q : Y × ℝ => phase (q.2 * x q.1) * (𝓕 (f : ℝ → ℂ) q.2 * (m q : ℂ))) :=
  (phase_continuous.measurable.comp (measurable_snd.mul (hx.comp measurable_fst))).mul
    (((profileFourier_continuous f).measurable.comp measurable_snd).mul (Complex.continuous_ofReal.measurable.comp hm))

private theorem multiplierAt_finsetSum {ι : Type*} (f : SchwartzMap ℝ ℂ) (S : Finset ι)
    (m : ι → ℝ → ℝ) (hm : ∀ i ∈ S, Measurable (m i))
    (M : ℝ) (hM : ∀ i ∈ S, ∀ η, ‖m i η‖ ≤ M) (x : ℝ) :
    multiplierAt f (fun η => ∑ i ∈ S, m i η) x =
      ∑ i ∈ S, multiplierAt f (m i) x := by
  unfold multiplierAt
  simp only [Complex.ofReal_sum, Finset.mul_sum]
  refine integral_finsetSum S fun i hi => ?_
  apply ((fourier_integrable f).norm.mul_const M).mono'
  · exact ((phase_continuous.measurable.comp (measurable_id.mul_const x)).mul
      ((profileFourier_continuous f).measurable.mul (Complex.continuous_ofReal.measurable.comp (hm i hi))))
        |>.aestronglyMeasurable
  · exact Eventually.of_forall fun η => (norm_multiplierIntegrand f x η _).le.trans
      (mul_le_mul_of_nonneg_left (hM i hi η) (norm_nonneg _))

private theorem average_multiplier (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f : SchwartzMap ℝ ℂ) (x : ℝ) (m : ℝ × ℝ → ℝ) (hm : Measurable m)
    (M : ℝ) (hM : ∀ᵐ q ∂ν.prod volume, ‖m q‖ ≤ M) :
    (∫ u, multiplierAt f (fun η => m (u, η)) x ∂ν) =
      multiplierAt f (fun η => ∫ u, m (u, η) ∂ν) x := by
  let G (u η : ℝ) := phase (η * x) * (𝓕 (f : ℝ → ℂ) η * (m (u, η) : ℂ))
  have hi : Integrable (uncurry G) (ν.prod volume) := by
    apply (((fourier_integrable f).norm.mul_const M).comp_snd ν).mono'
    · exact (measurable_multiplierIntegrand f (x := fun _ : ℝ => x) measurable_const hm).aestronglyMeasurable
    · filter_upwards [hM] with q hq
      exact (norm_multiplierIntegrand f x q.2 _).le.trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))
  change (∫ u, ∫ η, G u η ∂volume ∂ν) = _
  rw [integral_integral_swap hi]
  unfold multiplierAt
  apply integral_congr_ae
  filter_upwards with η
  simp only [G, integral_const_mul, integral_complex_ofReal]

private theorem latticeCenters_scaled (j hi : ℤ) (u : ℝ) (m : ℤ) :
    latticeCenters j (dyadicLength hi * u) m =
      dyadicLength j * (dyadicLength (hi - j) * u + 1 / 2 + m) := by
  have h : dyadicLength hi = dyadicLength j * dyadicLength (hi - j) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    omega
  unfold latticeCenters
  rw [h]
  ring

private theorem latticeLevel_spatial_continuous (φ f : SchwartzMap ℝ ℂ)
    (j hi : ℤ) (a v x : ℝ) :
    Continuous (fun u => latticeLevel φ f j a v (dyadicLength hi * u) x) := by
  let l := dyadicLength j
  let c := selectedCenterFrequency j a v
  let g := schwartzDilation (schwartzCenterContribution φ f l (dyadicLength_pos j) c x) l
    (dyadicLength_pos j).ne'
  have hg (z : ℝ) : g z = centerContribution φ f l c (l * z) x := by
    rw [schwartzDilation_apply, schwartzCenterContribution_apply]
  by_cases ha : activeUpper j a
  · simp only [latticeLevel, ha, ↓reduceIte, latticeCenters_scaled]
    change Continuous (fun u => ∑' m : ℤ, centerContribution φ f l c
      (l * (dyadicLength (hi - j) * u + 1 / 2 + m)) x)
    simp_rw [← hg]
    exact (schwartzTranslate_continuous g).comp (by fun_prop)
  · simp [latticeLevel, ha, continuous_const]

private theorem frequencyWindow_center (φ : SchwartzMap ℝ ℂ) (j : ℤ) (n v η : ℝ)
    (ha : activeUpper j (n + v)) :
    frequencyWindow φ (dyadicLength j * (n - η)) (dyadicLength j * (n + v)) =
      ‖𝓕 (φ : ℝ → ℂ) (dyadicLength j * (η - selectedCenterFrequency j (n + v) v))‖ ^ 2 := by
  unfold frequencyWindow
  have hm : Int.fract (dyadicLength j * (n + v)) ∈ Ici (1 / 2 : ℝ) := ha
  rw [indicator_of_mem hm]
  congr 3
  unfold selectedCenterFrequency activeFrequency Int.fract
  have h := (dyadicLength_pos j).ne'
  field_simp [h]
  ring

private theorem latticeLevel_spatial_average (φ f : SchwartzMap ℝ ℂ) {j hi : ℤ}
    (hj : j ≤ hi) (n v x : ℝ) :
    (∫ u in (0 : ℝ)..1, latticeLevel φ f j (n + v) v (dyadicLength hi * u) x) =
      multiplierAt f (fun η => frequencyWindow φ (dyadicLength j * (n - η))
        (dyadicLength j * (n + v))) x := by
  by_cases ha : activeUpper j (n + v)
  · simp only [latticeLevel, ha, ↓reduceIte, latticeCenters_scaled]
    simp_rw [frequencyWindow_center φ j n v _ ha]
    exact centerContribution_average φ f hj _ x
  · simp only [latticeLevel, ha, ↓reduceIte, intervalIntegral.integral_zero]
    unfold multiplierAt
    have hm : Int.fract (dyadicLength j * (n + v)) ∉ Ici (1 / 2 : ℝ) := ha
    simp only [frequencyWindow, indicator_of_notMem hm, Complex.ofReal_zero, mul_zero, integral_zero]

private def frequencySymbol (φ : SchwartzMap ℝ ℂ) (lo hi : ℤ) (n v η : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc lo hi, frequencyWindow φ (dyadicLength j * (n - η))
    (dyadicLength j * (n + v))

private theorem frequencySymbol_measurable {Y : Type*} [MeasurableSpace Y]
    (φ : SchwartzMap ℝ ℂ) (lo hi : ℤ) {n v η : Y → ℝ}
    (hn : Measurable n) (hv : Measurable v) (hη : Measurable η) :
    Measurable (fun q => frequencySymbol φ lo hi (n q) (v q) (η q)) :=
  Finset.measurable_fun_sum _ fun j _ => (frequencyWindow_measurable φ).comp
    (((hn.sub hη).const_mul (dyadicLength j)).prodMk ((hn.add hv).const_mul (dyadicLength j)))

private theorem frequencySymbol_bound (φ : SchwartzMap ℝ ℂ) (lo hi : ℤ) (n v η : ℝ) :
    ‖frequencySymbol φ lo hi n v η‖ ≤ (Finset.Icc lo hi).card *
      (SchwartzMap.seminorm ℝ 0 0 (𝓕 φ)) ^ 2 := by
  unfold frequencySymbol
  exact (norm_sum_le _ _).trans (by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.Icc lo hi)
      (fun j _ => frequencyWindow_bound φ (dyadicLength j * (n - η)) (dyadicLength j * (n + v))))

private theorem latticeOutput_spatial_average (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    (lo hi : ℤ) (v x : ℝ) :
    (∫ u, latticeOutput φ f N lo hi v (dyadicLength hi * u) x ∂unitVolume) =
      multiplierAt f (frequencySymbol φ lo hi (N x) v) x := by
  change (∫ u in Ioc (0 : ℝ) 1, latticeOutput φ f N lo hi v (dyadicLength hi * u) x) = _
  rw [← intervalIntegral.integral_of_le zero_le_one]
  unfold latticeOutput frequencySymbol
  let m (j : ℤ) (η : ℝ) := frequencyWindow φ (dyadicLength j * (N x - η))
    (dyadicLength j * (N x + v))
  have hm (j : ℤ) : Measurable (m j) :=
    (frequencyWindow_measurable φ).comp
      (((measurable_const.sub measurable_id).const_mul _).prodMk measurable_const)
  change _ = multiplierAt f (fun η => ∑ j ∈ Finset.Icc lo hi, m j η) x
  rw [intervalIntegral.integral_finsetSum (fun j _ =>
    (latticeLevel_spatial_continuous φ f j hi (N x + v) v x).intervalIntegrable _ _),
    multiplierAt_finsetSum f (Finset.Icc lo hi) m (fun j _ => hm j)
      ((SchwartzMap.seminorm ℝ 0 0 (𝓕 φ)) ^ 2) (fun j _ _ => frequencyWindow_bound φ _ _)]
  apply Finset.sum_congr rfl
  intro j hj
  exact latticeLevel_spatial_average φ f (Finset.mem_Icc.mp hj).2 (N x) v x

private theorem spatialAverage_bound (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    (hN : Measurable N) (lo hi : ℤ) (v p : ℝ) (hp : 1 < p) (K : ℝ≥0∞)
    (hK : ∀ (Q : Finset Tile) (M : ℝ → ℝ) (g : ℝ → ℂ), Measurable M → MemLp g (ENNReal.ofReal p) volume →
      MemLp (packetOutput Q M φ g) (ENNReal.ofReal p) volume ∧
        eLpNorm (packetOutput Q M φ g) (ENNReal.ofReal p) volume ≤ K * eLpNorm g (ENNReal.ofReal p) volume) :
    eLpNorm (fun x => multiplierAt f (frequencySymbol φ lo hi (N x) v) x)
        (ENNReal.ofReal p) volume ≤ K * eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume := by
  simp_rw [← latticeOutput_spatial_average φ f N lo hi v]
  let F (q : ℝ × ℝ) := latticeOutput φ f N lo hi v (dyadicLength hi * q.2) q.1
  let args (q : ℝ × ℝ) : ℝ × ℝ × ℝ := (v, dyadicLength hi * q.2, q.1)
  have hm : Measurable args :=
    measurable_const.prodMk ((measurable_snd.const_mul (dyadicLength hi)).prodMk measurable_fst)
  have hF : Measurable F := by
    change Measurable ((fun q : ℝ × ℝ × ℝ => latticeOutput φ f N lo hi q.1 q.2.1 q.2.2) ∘ args)
    exact (latticeOutput_measurable φ f N hN lo hi).comp hm
  exact eLpNorm_probability_average unitVolume hp F hF
    (Eventually.of_forall fun s => latticeOutput_bound φ f N hN lo hi v
      (dyadicLength hi * s) (ENNReal.ofReal p) K hK)

private def scaleSymbol (φ : SchwartzMap ℝ ℂ) (lo hi : ℤ) (r z : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc lo hi, packetAverageB φ (r * dyadicLength j * z)

private def scaleAverage (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    (lo hi : ℤ) (r x : ℝ) : ℂ :=
  multiplierAt f (fun η => scaleSymbol φ lo hi r (N x - η)) x

private theorem integral_frequencySymbol (φ : SchwartzMap ℝ ℂ) (lo hi : ℤ) (n η : ℝ) :
    (∫ v, frequencySymbol φ lo hi n (dyadicLength (-lo) * v) η ∂unitVolume) =
      scaleSymbol φ lo hi 1 (n - η) := by
  change (∫ v in Ioc (0 : ℝ) 1, frequencySymbol φ lo hi n (dyadicLength (-lo) * v) η) = _
  rw [← intervalIntegral.integral_of_le zero_le_one]
  unfold frequencySymbol scaleSymbol
  have h (j : ℤ) (v : ℝ) :
      dyadicLength j * (n + dyadicLength (-lo) * v) = dyadicLength (j - lo) * v + dyadicLength j * n := by
    unfold dyadicLength
    rw [sub_eq_add_neg, zpow_add₀ (a := (2 : ℝ)) two_ne_zero]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    apply intervalIntegrable_iff.2
    refine IntegrableOn.of_bound (lt_of_le_of_lt (measure_mono uIoc_subset_uIcc) isCompact_Icc.measure_lt_top)
      ?_ ((SchwartzMap.seminorm ℝ 0 0 (𝓕 φ)) ^ 2)
      (Eventually.of_forall fun v => frequencyWindow_bound φ _ _)
    exact ((frequencyWindow_measurable φ).comp (measurable_const.prodMk (by fun_prop))).aestronglyMeasurable)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [one_mul]
  exact integral_frequencyWindow_at_scale φ (Finset.mem_Icc.mp hj).1 _ _

set_option maxHeartbeats 1200000 in
private theorem scaleAverage_one_bound (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    (hN : Measurable N) (lo hi : ℤ) (p : ℝ) (hp : 1 < p) (K : ℝ≥0∞)
    (hK : ∀ (Q : Finset Tile) (M : ℝ → ℝ) (g : ℝ → ℂ), Measurable M → MemLp g (ENNReal.ofReal p) volume →
      MemLp (packetOutput Q M φ g) (ENNReal.ofReal p) volume ∧
        eLpNorm (packetOutput Q M φ g) (ENNReal.ofReal p) volume ≤ K * eLpNorm g (ENNReal.ofReal p) volume) :
    eLpNorm (scaleAverage φ f N lo hi 1) (ENNReal.ofReal p) volume ≤
      K * eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume := by
  let G (x v : ℝ) := multiplierAt f (frequencySymbol φ lo hi (N x) (dyadicLength (-lo) * v)) x
  have hG : Measurable (uncurry G) := by
    exact (measurable_multiplierIntegrand f (x := Prod.fst) measurable_fst
      (frequencySymbol_measurable φ lo hi ((hN.comp measurable_fst).comp measurable_fst)
        (measurable_fst.snd.const_mul (dyadicLength (-lo))) measurable_snd)).stronglyMeasurable
          |>.integral_prod_right' |>.measurable
  have hEq (x : ℝ) : (∫ v, G x v ∂unitVolume) = scaleAverage φ f N lo hi 1 x := by
    rw [show (∫ v, G x v ∂unitVolume) =
      (∫ v, multiplierAt f (fun η => frequencySymbol φ lo hi (N x) (dyadicLength (-lo) * v) η) x
        ∂unitVolume) by rfl]
    rw [average_multiplier unitVolume f x _
      (frequencySymbol_measurable φ lo hi measurable_const (measurable_fst.const_mul _) measurable_snd)
      _ (Eventually.of_forall fun q => frequencySymbol_bound φ lo hi (N x) (dyadicLength (-lo) * q.1) q.2)]
    exact multiplierAt_congr f (funext (integral_frequencySymbol φ lo hi (N x))) x
  have hSlice (v : ℝ) : eLpNorm (fun x => G x v) (ENNReal.ofReal p) volume ≤
      K * eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume :=
    spatialAverage_bound φ f N hN lo hi (dyadicLength (-lo) * v) p hp K hK
  have hav := eLpNorm_probability_average unitVolume hp (uncurry G) hG (Eventually.of_forall hSlice)
  change eLpNorm (fun x => ∫ v, G x v ∂unitVolume) (ENNReal.ofReal p) volume ≤ _ at hav
  rw [funext hEq] at hav
  exact hav


private theorem packetAverageB_bound (φ : SchwartzMap ℝ ℂ) (z : ℝ) :
    ‖packetAverageB φ z‖ ≤ (SchwartzMap.seminorm ℝ 0 0 (𝓕 φ)) ^ 2 := by
  unfold packetAverageB
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (SchwartzMap.seminorm ℝ 0 0 (𝓕 φ)) ^ 2)
    (fun t _ => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← SchwartzMap.fourier_coe]
    exact pow_le_pow_left₀ (norm_nonneg _) ((𝓕 φ).norm_le_seminorm ℝ _) _
  · rw [show |1 - 1 / 2| = (1 / 2 : ℝ) by norm_num]
    nlinarith only [sq_nonneg ((SchwartzMap.seminorm ℝ 0 0) (𝓕 φ))]

private theorem scaleSymbol_bound (φ : SchwartzMap ℝ ℂ) (lo hi : ℤ) (r z : ℝ) :
    ‖scaleSymbol φ lo hi r z‖ ≤ (Finset.Icc lo hi).card *
      (SchwartzMap.seminorm ℝ 0 0 (𝓕 φ)) ^ 2 := by
  unfold scaleSymbol
  exact (norm_sum_le _ _).trans (by
    simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.Icc lo hi)
      (fun j _ => packetAverageB_bound φ (r * dyadicLength j * z)))

private theorem scaleSymbol_measurable {Y : Type*} [MeasurableSpace Y]
    (φ : SchwartzMap ℝ ℂ) (lo hi : ℤ) {r z : Y → ℝ} (hr : Measurable r) (hz : Measurable z) :
    Measurable (fun q => scaleSymbol φ lo hi (r q) (z q)) :=
  Finset.measurable_fun_sum _ fun j _ => (packetAverageB_continuous φ).measurable.comp
    ((hr.mul_const (dyadicLength j)).mul hz)

private theorem scaleAverage_measurable (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    (hN : Measurable N) (lo hi : ℤ) :
    Measurable (fun q : ℝ × ℝ => scaleAverage φ f N lo hi q.2 q.1) :=
  (measurable_multiplierIntegrand f (x := Prod.fst) measurable_fst (scaleSymbol_measurable φ lo hi
    measurable_fst.snd ((hN.comp measurable_fst.fst).sub measurable_snd))).stronglyMeasurable
      |>.integral_prod_right' |>.measurable

private theorem fourier_dilation (f : SchwartzMap ℝ ℂ) (r : ℝ) (hr : 0 < r) (η : ℝ) :
    𝓕 (schwartzDilation f r hr.ne' : ℝ → ℂ) η =
      (r⁻¹ : ℂ) * 𝓕 (f : ℝ → ℂ) (r⁻¹ * η) := by
  have he : scaledWave f r⁻¹ (inv_pos.mpr hr) 0 = schwartzDilation f r hr.ne' := by
    ext x
    simp [phase, div_eq_inv_mul]
  rw [← he, fourier_scaledWave, sub_zero, Complex.ofReal_inv]

private theorem scaleAverage_dilation (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ) (lo hi : ℤ)
    (r : ℝ) (hr : 0 < r) (x : ℝ) :
    scaleAverage φ f N lo hi r x =
      scaleAverage φ (schwartzDilation f r hr.ne') (fun y => r * N (r * y)) lo hi 1 (r⁻¹ * x) := by
  let G (η : ℝ) := phase (η * (r⁻¹ * x)) * (𝓕 (f : ℝ → ℂ) (r⁻¹ * η) *
    (scaleSymbol φ lo hi 1 (r * N x - η) : ℂ))
  have he : r * (r⁻¹ * x) = x := by rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
  have hG : (∫ η, G (r * η)) = (r⁻¹ : ℂ) * ∫ η, G η := by
    simpa only [abs_of_pos (inv_pos.mpr hr), Complex.real_smul, Complex.ofReal_inv]
      using Measure.integral_comp_mul_left G r
  have hlo (η : ℝ) : scaleSymbol φ lo hi r (N x - η) = scaleSymbol φ lo hi 1 (r * N x - r * η) := by
    unfold scaleSymbol
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    ring
  unfold scaleAverage multiplierAt
  simp only [fourier_dilation f r hr, he]
  calc
    _ = ∫ η, G (r * η) := by
      apply integral_congr_ae
      filter_upwards with η
      have hinv (t : ℝ) : r⁻¹ * (r * t) = t := by
        rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      simp only [G, hinv, hlo]
      rw [show r * η * (r⁻¹ * x) = η * x by field_simp [hr.ne']]
    _ = _ := by
      rw [hG, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with η
      unfold G
      ring

private theorem eLpNorm_dilation {g : ℝ → ℂ} (hg : Measurable g) {p : ℝ} (hp : 0 < p)
    {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun x => g (r * x)) (ENNReal.ofReal p) volume =
      ENNReal.ofReal r⁻¹ ^ p⁻¹ * eLpNorm g (ENNReal.ofReal p) volume := by
  change eLpNorm (g ∘ fun x => r * x) (ENNReal.ofReal p) volume = _
  rw [← eLpNorm_map_measure hg.aestronglyMeasurable
    (show Measurable (fun x : ℝ => r * x) by fun_prop).aemeasurable, Real.map_volume_mul_left hr.ne',
    abs_of_pos (inv_pos.mpr hr),
    eLpNorm_smul_measure_of_ne_zero_of_ne_top (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    smul_eq_mul, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le]

set_option maxHeartbeats 1200000 in
private theorem scaleAverage_bound (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    (hN : Measurable N) (lo hi : ℤ) (p : ℝ) (hp : 1 < p) (K : ℝ≥0∞)
    (hK : ∀ (Q : Finset Tile) (M : ℝ → ℝ) (g : ℝ → ℂ), Measurable M → MemLp g (ENNReal.ofReal p) volume →
      MemLp (packetOutput Q M φ g) (ENNReal.ofReal p) volume ∧
        eLpNorm (packetOutput Q M φ g) (ENNReal.ofReal p) volume ≤ K * eLpNorm g (ENNReal.ofReal p) volume)
    (r : ℝ) (hr : 0 < r) :
    eLpNorm (scaleAverage φ f N lo hi r) (ENNReal.ofReal p) volume ≤
      K * eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume := by
  let P := ENNReal.ofReal p
  let f' := schwartzDilation f r hr.ne'
  let N' (y : ℝ) := r * N (r * y)
  have hm : Measurable N' := (hN.comp (measurable_id.const_mul r)).const_mul r
  have hG : Measurable (scaleAverage φ f' N' lo hi 1) := by
    change Measurable ((fun q : ℝ × ℝ => scaleAverage φ f' N' lo hi q.2 q.1) ∘ (fun x => (x, (1 : ℝ))))
    exact (scaleAverage_measurable φ f' N' hm lo hi).comp (measurable_id.prodMk measurable_const)
  have hfc : (f' : ℝ → ℂ) = fun y => f (r * y) := funext (schwartzDilation_apply f r hr.ne')
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hc : ENNReal.ofReal r ^ p⁻¹ * ENNReal.ofReal r⁻¹ ^ p⁻¹ = 1 := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp0.le),
      ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one, ENNReal.one_rpow]
  calc
    eLpNorm (scaleAverage φ f N lo hi r) P volume =
        ENNReal.ofReal r ^ p⁻¹ * eLpNorm (scaleAverage φ f' N' lo hi 1) P volume := by
      rw [show scaleAverage φ f N lo hi r = fun x => scaleAverage φ f' N' lo hi 1 (r⁻¹ * x) from
        funext (scaleAverage_dilation φ f N lo hi r hr), eLpNorm_dilation hG hp0 (inv_pos.mpr hr), inv_inv]
    _ ≤ ENNReal.ofReal r ^ p⁻¹ * (K * eLpNorm (f' : ℝ → ℂ) P volume) :=
      mul_le_mul' le_rfl (scaleAverage_one_bound φ f' N' hm lo hi p hp K hK)
    _ = K * eLpNorm (f : ℝ → ℂ) P volume := by
      rw [hfc, eLpNorm_dilation f.continuous.measurable hp0 hr]
      calc
        _ = (ENNReal.ofReal r ^ p⁻¹ * ENNReal.ofReal r⁻¹ ^ p⁻¹) *
            (K * eLpNorm (f : ℝ → ℂ) P volume) := by ac_rfl
        _ = _ := by rw [hc, one_mul]

private abbrev dilationVolume : Measure ℝ := volume.restrict (Ioc 1 2)

private instance : IsProbabilityMeasure dilationVolume :=
  ⟨by norm_num [dilationVolume, Real.volume_Ioc]⟩

private theorem integral_one_scale (φ : SchwartzMap ℝ ℂ) (j : ℤ) (z : ℝ) :
    (∫ r in (1 : ℝ)..2, packetAverageB φ (r * dyadicLength j * z) / r) =
      ∫ t in dyadicLength j..dyadicLength (j + 1), packetAverageB φ (t * z) / t := by
  let l := dyadicLength j
  have hl := dyadicLength_pos j
  let g (t : ℝ) := packetAverageB φ (t * z) / t
  have h (r : ℝ) : packetAverageB φ (r * l * z) / r = l * g (r * l) := by
    by_cases hr : r = 0
    · simp [hr, g]
    · unfold g
      field_simp [hr, hl.ne']
      exact (mul_div_cancel_left₀ _ hl.ne').symm
  change (∫ r in (1 : ℝ)..2, packetAverageB φ (r * l * z) / r) = _
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_right,
    one_mul, show (2 : ℝ) * l = dyadicLength (j + 1) by
      change 2 * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 1)
      rw [zpow_add_one₀ two_ne_zero, mul_comm]]

private theorem integral_scaleSymbol (φ : SchwartzMap ℝ ℂ) {lo hi : ℤ} (hlo : lo ≤ hi)
    (z : ℝ) :
    (∫ r, scaleSymbol φ lo hi r z / r ∂dilationVolume) =
      ∫ t in dyadicLength lo..dyadicLength (hi + 1), packetAverageB φ (t * z) / t := by
  let g (t : ℝ) := packetAverageB φ (t * z) / t
  have hg : ContinuousOn g (Ioi 0) :=
    ((packetAverageB_continuous φ).comp (continuous_id.mul continuous_const)).continuousOn.div
      continuousOn_id (fun _ h => h.ne')
  have hi_int (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
      IntervalIntegrable g volume a b :=
    (hg.mono (fun _ ht => ha.trans_le ht.1)).intervalIntegrable_of_Icc hab
  change (∫ r in Ioc (1 : ℝ) 2, scaleSymbol φ lo hi r z / r) = _
  rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  unfold scaleSymbol
  simp_rw [Finset.sum_div]
  have hInt (j : ℤ) : IntervalIntegrable
      (fun r => packetAverageB φ (r * dyadicLength j * z) / r) volume 1 2 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num : (1 : ℝ) ≤ 2)
    apply ContinuousOn.div _ continuousOn_id (fun t ht => (zero_lt_one.trans_le ht.1).ne')
    exact ((packetAverageB_continuous φ).comp (by fun_prop)).continuousOn
  rw [intervalIntegral.integral_finsetSum (fun j _ => hInt j)]
  simp_rw [integral_one_scale]
  change (∑ j ∈ Finset.Icc lo hi, ∫ t in dyadicLength j..dyadicLength (j + 1), g t) = _
  revert hlo
  refine Int.inductionOn' (motive := fun k => lo ≤ k →
    (∑ j ∈ Finset.Icc lo k, ∫ t in dyadicLength j..dyadicLength (j + 1), g t) =
      ∫ t in dyadicLength lo..dyadicLength (k + 1), g t) hi lo ?_ ?_ ?_
  · intro _
    simp
  · intro j hj ih _
    have hj1 : lo ≤ j + 1 := by omega
    have he : Finset.Icc lo (j + 1) = insert (j + 1) (Finset.Icc lo j) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp), ih hj, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hi_int _ _ (dyadicLength_pos _) (dyadicLength_pos _) (zpow_right_mono₀ (by norm_num) hj1))
      (hi_int _ _ (dyadicLength_pos _) (dyadicLength_pos _) (zpow_right_mono₀ (by norm_num) (by omega)))
  · intro j hj ih h
    omega

private theorem packetAverageOutput_eq_average (φ f : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    {lo hi : ℤ} (hlo : lo ≤ hi) (x : ℝ) :
    packetAverageOutput φ N f lo hi x =
      ∫ r, (r⁻¹ : ℝ) • scaleAverage φ f N lo hi r x ∂dilationVolume := by
  let m (q : ℝ × ℝ) := scaleSymbol φ lo hi q.1 (N x - q.2) / q.1
  have hm : Measurable m := (scaleSymbol_measurable φ lo hi measurable_fst
    (measurable_const.sub measurable_snd)).div measurable_fst
  let C : ℝ := (Finset.Icc lo hi).card * (SchwartzMap.seminorm ℝ 0 0 (𝓕 φ)) ^ 2
  have hb : ∀ᵐ q ∂dilationVolume.prod volume, ‖m q‖ ≤ C := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm measurable_const)]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (1 : ℝ)) (b := 2))]
      with r hr
    refine Eventually.of_forall fun η => ?_
    change ‖scaleSymbol φ lo hi r (N x - η) / r‖ ≤ C
    rw [norm_div, Real.norm_eq_abs r, abs_of_pos (zero_lt_one.trans hr.1), div_le_iff₀ (zero_lt_one.trans hr.1)]
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    exact (scaleSymbol_bound φ lo hi r (N x - η)).trans (le_mul_of_one_le_right hC hr.1.le)
  have he (r : ℝ) : (r⁻¹ : ℝ) • scaleAverage φ f N lo hi r x =
      multiplierAt f (fun η => m (r, η)) x := by
    unfold scaleAverage multiplierAt
    simp only [Complex.real_smul, ← integral_const_mul, m, Complex.ofReal_div, Complex.ofReal_inv]
    apply integral_congr_ae
    filter_upwards with η
    ring
  simp_rw [he]
  rw [average_multiplier dilationVolume f x m hm C hb]
  unfold packetAverageOutput
  rw [inverseFourier_apply]
  unfold multiplierAt
  simp_rw [m, integral_scaleSymbol φ hlo]

theorem packetAverage_bound_conditional (h : FinitePacketOperatorBound) : PacketAverageBound := by
  intro φ hφ p hp
  obtain ⟨C, hC, H⟩ := h φ hφ p hp
  refine ⟨C, hC, fun N f lo hi hN hlo => ?_⟩
  let P := ENNReal.ofReal p
  let K := ENNReal.ofReal C
  have hK (Q : Finset Tile) (M : ℝ → ℝ) (g : ℝ → ℂ) (hM : Measurable M) (hg : MemLp g P volume) :
      MemLp (packetOutput Q M φ g) P volume ∧
        eLpNorm (packetOutput Q M φ g) P volume ≤ K * eLpNorm g P volume :=
    (H Q M g hM hg).2
  let F (q : ℝ × ℝ) := (q.2⁻¹ : ℝ) • scaleAverage φ f N lo hi q.2 q.1
  have hF : Measurable F := measurable_snd.inv.smul (scaleAverage_measurable φ f N hN lo hi)
  have hSlice : ∀ᵐ r ∂dilationVolume, eLpNorm (fun x => F (x, r)) P volume ≤
      K * eLpNorm (f : ℝ → ℂ) P volume := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (1 : ℝ)) (b := 2))]
      with r hr
    change eLpNorm ((r⁻¹ : ℝ) • scaleAverage φ f N lo hi r) P volume ≤ _
    have hr0 : 0 < r := zero_lt_one.trans hr.1
    have hb : ‖(r⁻¹ : ℝ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr0), ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hr.1.le)
    calc
      _ ≤ ‖(r⁻¹ : ℝ)‖ₑ * eLpNorm (scaleAverage φ f N lo hi r) P volume := eLpNorm_const_smul_le
      _ ≤ 1 * (K * eLpNorm (f : ℝ → ℂ) P volume) :=
        mul_le_mul' hb (scaleAverage_bound φ f N hN lo hi p hp K hK r hr0)
      _ = _ := one_mul _
  have hBound := eLpNorm_probability_average dilationVolume hp F hF hSlice
  have he : packetAverageOutput φ N f lo hi = fun x => ∫ r, F (x, r) ∂dilationVolume :=
    funext (packetAverageOutput_eq_average φ f N hlo)
  rw [← he] at hBound
  exact ⟨hBound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp P volume).eLpNorm_lt_top), hBound⟩

end

end FourierAN06.TimeFrequency

theorem _root_.«FourierAN06».«TimeFrequency».«admissibleProfile_exists» : _root_.«Specs».«FourierAN06».«TimeFrequency».«AdmissibleProfileExists» :=
  @_root_.«FourierAN06».«TimeFrequency».«admissibleProfile_exists_conditional»
noncomputable def _root_.«FourierAN06».«TimeFrequency».«packetAverageB» : _root_.«Specs».«FourierAN06».«TimeFrequency».«PacketAverageBType» :=
  @_root_.«FourierAN06».«TimeFrequency».«packetAverageB_conditional»
noncomputable def _root_.«FourierAN06».«TimeFrequency».«packetAverageMass» : _root_.«Specs».«FourierAN06».«TimeFrequency».«PacketAverageMassType» :=
  @_root_.«FourierAN06».«TimeFrequency».«packetAverageMass_conditional»
noncomputable def _root_.«FourierAN06».«TimeFrequency».«packetAverageOutput» : _root_.«Specs».«FourierAN06».«TimeFrequency».«PacketAverageOutputType» :=
  @_root_.«FourierAN06».«TimeFrequency».«packetAverageOutput_conditional»
theorem _root_.«FourierAN06».«TimeFrequency».«packetAverage_bound» : _root_.«Specs».«FourierAN06».«TimeFrequency».«PacketAverageBound» :=
  @_root_.«FourierAN06».«TimeFrequency».«packetAverage_bound_conditional» (@_root_.«FourierAN06».«TimeFrequency».«finitePacketOperator_bound»)
theorem _root_.«FourierAN06».«TimeFrequency».«packetAverage_profile» : _root_.«Specs».«FourierAN06».«TimeFrequency».«PacketAverageProfile» :=
  @_root_.«FourierAN06».«TimeFrequency».«packetAverage_profile_conditional»

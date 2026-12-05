import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.HalfLineProjection
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.PacketAveraging
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Analysis.SpecificLimits.Basic

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.PacketAveraging
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Topology

set_option autoImplicit false

namespace FourierAN06.TimeFrequency

open Specs.FourierAN06.TimeFrequency

noncomputable section

-- Keep the symbol data tied to the frozen definitions when the upstream module is imported.
local notation "packetAverageB" => Specs.FourierAN06.TimeFrequency.packetAverageB
local notation "packetAverageMass" => Specs.FourierAN06.TimeFrequency.packetAverageMass
local notation "packetAverageOutput" => Specs.FourierAN06.TimeFrequency.packetAverageOutput

def halfLineProjection_conditional : HalfLineProjectionType := halfLineProjection

def maximalHalfLineProjection_conditional : MaximalHalfLineProjectionType :=
  maximalHalfLineProjection

private def projectionIntegrand (f : SchwartzMap ℝ ℂ) (x η : ℝ) : ℂ :=
  Real.fourierChar (η * x) • 𝓕 (f : ℝ → ℂ) η

private theorem continuous_fourier_schwartz (f : SchwartzMap ℝ ℂ) :
    Continuous (𝓕 (f : ℝ → ℂ)) := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 f).continuous

private theorem integrable_fourier_schwartz (f : SchwartzMap ℝ ℂ) :
    Integrable (𝓕 (f : ℝ → ℂ)) volume := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 f).integrable

private theorem continuous_projectionIntegrand (f : SchwartzMap ℝ ℂ) :
    Continuous (fun z : ℝ × ℝ => projectionIntegrand f z.1 z.2) :=
  (Real.continuous_fourierChar.comp (continuous_snd.mul continuous_fst)).smul
    ((continuous_fourier_schwartz f).comp continuous_snd)

private theorem integrable_projectionIntegrand (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    Integrable (projectionIntegrand f x) volume := by
  have hc : Continuous (projectionIntegrand f x) :=
    (continuous_projectionIntegrand f).comp (continuous_const.prodMk continuous_id)
  exact (integrable_fourier_schwartz f).norm.mono hc.aestronglyMeasurable
    (ae_of_all _ fun η => by simp [projectionIntegrand])

private theorem measurable_projection_selector (f : SchwartzMap ℝ ℂ) {N : ℝ → ℝ}
    (hN : Measurable N) : Measurable (fun x => halfLineProjection f (N x) x) := by
  let s : Set (ℝ × ℝ) := {z | z.2 < N z.1}
  have hs : MeasurableSet s := measurableSet_lt measurable_snd (hN.comp measurable_fst)
  have hm := (continuous_projectionIntegrand f).measurable.indicator hs
  have hi := (hm.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  convert hi using 1
  ext x
  simp only [halfLineProjection, projectionIntegrand, ← integral_indicator measurableSet_Iio]
  rfl

private theorem continuous_projection_cutoff (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    Continuous (fun u => halfLineProjection f u x) := by
  rw [continuous_iff_continuousAt]
  intro u
  have hi : IntegrableOn (projectionIntegrand f x) (Iio (u + 1)) :=
    (integrable_projectionIntegrand f x).integrableOn
  have h := hi.continuousOn_Iic_primitive_Iio u (show u ∈ Iic (u + 1) from (lt_add_one u).le)
  exact h.continuousAt (Iic_mem_nhds (lt_add_one u))

private theorem norm_projection_le (f : SchwartzMap ℝ ℂ) (u x : ℝ) :
    ‖halfLineProjection f u x‖ ≤ ∫ η, ‖𝓕 (f : ℝ → ℂ) η‖ := by
  change ‖∫ η in Iio u, projectionIntegrand f x η‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [projectionIntegrand, Circle.norm_smul]
  exact setIntegral_le_integral (integrable_fourier_schwartz f).norm
    (ae_of_all _ fun _ => norm_nonneg _)

private def scaleSymbol (φ : SchwartzMap ℝ ℂ) (lo hi : ℤ) (q : ℝ) : ℝ :=
  ∫ t in (2 : ℝ) ^ lo..(2 : ℝ) ^ (hi + 1), packetAverageB φ (t * q) / t

private theorem measurable_packetAverageB (φ : SchwartzMap ℝ ℂ) :
    Measurable (packetAverageB φ) := by
  have h : Measurable (fun z : ℝ × ℝ => ‖𝓕 (φ : ℝ → ℂ) (z.2 - 1 / 4 - z.1)‖ ^ 2) :=
    (((continuous_fourier_schwartz φ).comp
      ((continuous_snd.sub continuous_const).sub continuous_fst)).norm.pow 2).measurable
  change Measurable (fun z => ∫ r in (1 / 2 : ℝ)..1, ‖𝓕 (φ : ℝ → ℂ) (r - 1 / 4 - z)‖ ^ 2)
  simpa only [intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    using (h.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc (1 / 2 : ℝ) 1))).measurable

private theorem scaleLower_le_upper {lo hi : ℤ} (h : lo ≤ hi) :
    (2 : ℝ) ^ lo ≤ (2 : ℝ) ^ (hi + 1) :=
  zpow_le_zpow_right₀ (by norm_num) (by omega)

private theorem measurable_scaleSymbol (φ : SchwartzMap ℝ ℂ) {lo hi : ℤ} (h : lo ≤ hi) :
    Measurable (scaleSymbol φ lo hi) := by
  have hm : Measurable (fun z : ℝ × ℝ => packetAverageB φ (z.2 * z.1) / z.2) :=
    ((measurable_packetAverageB φ).comp (measurable_snd.mul measurable_fst)).div measurable_snd
  change Measurable (fun q => ∫ t in (2 : ℝ) ^ lo..(2 : ℝ) ^ (hi + 1),
    packetAverageB φ (t * q) / t)
  simpa only [intervalIntegral.integral_of_le (scaleLower_le_upper h)] using
    (hm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc ((2 : ℝ) ^ lo) ((2 : ℝ) ^ (hi + 1))))).measurable

private theorem packetAverageB_eq_zero {φ : SchwartzMap ℝ ℂ}
    (hs : tsupport (packetAverageB φ) ⊆ Icc (1 / 8) (7 / 8)) {z : ℝ}
    (hz : z ∉ Icc (1 / 8 : ℝ) (7 / 8)) : packetAverageB φ z = 0 := by
  by_contra hn
  exact hz (hs (subset_tsupport _ hn))

private theorem scaleSymbol_of_nonpos {φ : SchwartzMap ℝ ℂ} {lo hi : ℤ}
    (h : lo ≤ hi) (hs : tsupport (packetAverageB φ) ⊆ Icc (1 / 8) (7 / 8))
    {q : ℝ} (hq : q ≤ 0) : scaleSymbol φ lo hi q = 0 := by
  rw [scaleSymbol, intervalIntegral.integral_of_le (scaleLower_le_upper h)]
  calc
    (∫ t in Ioc ((2 : ℝ) ^ lo) ((2 : ℝ) ^ (hi + 1)), packetAverageB φ (t * q) / t) =
        ∫ _ in Ioc ((2 : ℝ) ^ lo) ((2 : ℝ) ^ (hi + 1)), (0 : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      have ht0 : 0 ≤ t := (lt_trans (by positivity) ht.1).le
      change packetAverageB φ (t * q) / t = 0
      rw [packetAverageB_eq_zero hs, zero_div]
      exact fun hz => (by linarith [mul_nonpos_of_nonneg_of_nonpos ht0 hq, hz.1] : False)
    _ = 0 := by simp

private theorem scaleSymbol_of_pos {φ : SchwartzMap ℝ ℂ} {lo hi : ℤ} (h : lo ≤ hi)
    {q : ℝ} (hq : 0 < q) :
    scaleSymbol φ lo hi q =
      ∫ t in Ioc ((2 : ℝ) ^ lo * q) ((2 : ℝ) ^ (hi + 1) * q), packetAverageB φ t / t := by
  have hs := intervalIntegral.smul_integral_comp_mul_right
    (a := (2 : ℝ) ^ lo) (b := (2 : ℝ) ^ (hi + 1)) (fun t => packetAverageB φ t / t) q
  rw [intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right (scaleLower_le_upper h) hq.le)]
    at hs
  rw [← hs, smul_eq_mul, ← intervalIntegral.integral_const_mul, scaleSymbol]
  congr 1
  funext t
  rw [← mul_div_assoc, mul_comm q (packetAverageB φ (t * q)), mul_div_mul_right _ _ hq.ne']

private theorem scaleSymbol_bounds {φ : SchwartzMap ℝ ℂ}
    (hB : ∀ t, 0 ≤ packetAverageB φ t)
    (hs : tsupport (packetAverageB φ) ⊆ Icc (1 / 8) (7 / 8))
    (hI : IntegrableOn (fun t => packetAverageB φ t / t) (Ioi 0))
    (hm : 0 < packetAverageMass φ) {lo hi : ℤ} (h : lo ≤ hi) (q : ℝ) :
    0 ≤ scaleSymbol φ lo hi q ∧ scaleSymbol φ lo hi q ≤ packetAverageMass φ := by
  by_cases hq : 0 < q
  · rw [scaleSymbol_of_pos h hq]
    have hsub : Ioc ((2 : ℝ) ^ lo * q) ((2 : ℝ) ^ (hi + 1) * q) ⊆ Ioi 0 :=
      fun _ ht => lt_trans (by positivity) ht.1
    have hn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => packetAverageB φ t / t :=
      (ae_restrict_mem measurableSet_Ioi).mono fun t ht => div_nonneg (hB t) (mem_Ioi.mp ht).le
    refine ⟨setIntegral_nonneg measurableSet_Ioc
      (fun t ht => div_nonneg (hB t) (mem_Ioi.mp (hsub ht)).le), ?_⟩
    exact setIntegral_mono_set hI hn (ae_of_all _ hsub)
  · rw [scaleSymbol_of_nonpos h hs (le_of_not_gt hq)]
    exact ⟨le_rfl, hm.le⟩

private theorem symmetric_scales_order (n : ℕ) : -(n : ℤ) ≤ (n : ℤ) := by omega

/-- Once the rescaled interval contains the symbol's support, the truncated mass stabilizes. -/
private theorem eventually_scaleSymbol_eq {φ : SchwartzMap ℝ ℂ}
    (hs : tsupport (packetAverageB φ) ⊆ Icc (1 / 8) (7 / 8)) (q : ℝ) :
    ∀ᶠ n : ℕ in atTop, scaleSymbol φ (-(n : ℤ)) n q =
      if 0 < q then packetAverageMass φ else 0 := by
  by_cases hq : 0 < q
  · have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hlo : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℤ)) * q) atTop (𝓝 0) := by
      simpa only [zpow_neg, zpow_natCast, Pi.inv_apply, zero_mul] using hpow.inv_tendsto_atTop.mul_const q
    have hhi : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℤ) + 1) * q) atTop atTop := by
      have h := (hpow.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hq
      simpa only [Function.comp_apply, ← zpow_natCast, Nat.cast_add, Nat.cast_one] using h
    filter_upwards [tendsto_order.mp hlo |>.2 (1 / 8) (by norm_num),
      hhi.eventually_ge_atTop (7 / 8)] with n hnlo hnhi
    rw [ite_eq_left hq, scaleSymbol_of_pos (symmetric_scales_order n) hq,
      Specs.FourierAN06.TimeFrequency.packetAverageMass]
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    · exact fun _ ht => lt_trans (by positivity) ht.1
    · intro t ht
      rw [packetAverageB_eq_zero hs, zero_div]
      intro ht'
      exact ht.2 ⟨hnlo.trans_le ht'.1, ht'.2.trans hnhi⟩
  · exact Eventually.of_forall fun n => by
      rw [ite_eq_right hq, scaleSymbol_of_nonpos (symmetric_scales_order n) hs (le_of_not_gt hq)]

private theorem packetAverageOutput_eq_integral (φ : SchwartzMap ℝ ℂ) (N : ℝ → ℝ)
    (f : SchwartzMap ℝ ℂ) (lo hi : ℤ) (x : ℝ) :
    packetAverageOutput φ N f lo hi x =
      ∫ η, scaleSymbol φ lo hi (N x - η) • projectionIntegrand f x η := by
  rw [Specs.FourierAN06.TimeFrequency.packetAverageOutput, Real.fourierInv_eq]
  congr 1
  funext η
  simp only [Real.inner_apply, projectionIntegrand, scaleSymbol, Circle.smul_def, smul_eq_mul,
    Complex.real_smul]
  ring

private theorem tendsto_packetAverageOutput {φ : SchwartzMap ℝ ℂ}
    (hB : ∀ t, 0 ≤ packetAverageB φ t)
    (hs : tsupport (packetAverageB φ) ⊆ Icc (1 / 8) (7 / 8))
    (hI : IntegrableOn (fun t => packetAverageB φ t / t) (Ioi 0))
    (hm : 0 < packetAverageMass φ) (N : ℝ → ℝ) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    Tendsto (fun n : ℕ => packetAverageOutput φ N f (-(n : ℤ)) n x) atTop
      (𝓝 (packetAverageMass φ • halfLineProjection f (N x) x)) := by
  simp only [packetAverageOutput_eq_integral, halfLineProjection, ← integral_smul]
  rw [← integral_indicator measurableSet_Iio]
  refine tendsto_integral_of_dominated_convergence
    (fun η => packetAverageMass φ * ‖𝓕 (f : ℝ → ℂ) η‖)
    (fun n => ?_) ((integrable_fourier_schwartz f).norm.const_mul _) (fun n => ?_) ?_
  · exact (((measurable_scaleSymbol φ (symmetric_scales_order n)).comp
      (measurable_const.sub measurable_id)).aemeasurable.smul
      ((integrable_projectionIntegrand f x).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  · refine ae_of_all _ fun η => ?_
    obtain ⟨h0, hle⟩ := scaleSymbol_bounds hB hs hI hm (symmetric_scales_order n) (N x - η)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    simp only [projectionIntegrand, Circle.norm_smul]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  · refine ae_of_all _ fun η => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_scaleSymbol_eq hs (N x - η)] with n hn
    by_cases hη : η < N x
    · simp [hn, sub_pos.mpr hη, hη, projectionIntegrand]
    · simp [hn, not_lt.mpr (sub_nonpos.mpr (le_of_not_gt hη)), hη]

private theorem eLpNorm_le_of_pointwise_tendsto {E : Type*} [NormedAddCommGroup E]
    {p B : ℝ≥0∞} {F : ℕ → ℝ → E} {g : ℝ → E}
    (hF : ∀ n, AEStronglyMeasurable (F n) volume) (hg : AEStronglyMeasurable g volume)
    (hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x)))
    (hbound : ∀ n, eLpNorm (F n) p volume ≤ B) : eLpNorm g p volume ≤ B :=
  (Lp.eLpNorm_lim_le_liminf_eLpNorm hF g hg (ae_of_all _ hlim)).trans
    (liminf_le_of_frequently_le' (Frequently.of_forall hbound))

/-- Fatou applied after normalizing by the positive mass of the averaged symbol. -/
private theorem projection_selector_bound {φ : SchwartzMap ℝ ℂ}
    (hφ : AdmissibleProfile φ) (hprofile : PacketAverageProfile)
    {p C : ℝ}
    (hbound : ∀ (N : ℝ → ℝ) (f : SchwartzMap ℝ ℂ) (lo hi : ℤ),
      Measurable N → lo ≤ hi →
      MemLp (packetAverageOutput φ N f lo hi) (ENNReal.ofReal p) volume ∧
      eLpNorm (packetAverageOutput φ N f lo hi) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume)
    (f : SchwartzMap ℝ ℂ) {N : ℝ → ℝ} (hN : Measurable N) :
    eLpNorm (fun x => ‖halfLineProjection f (N x) x‖) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C / packetAverageMass φ) * eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume := by
  obtain ⟨hB, hs, hI, hm⟩ := hprofile φ hφ
  let F : ℕ → ℝ → ℂ := fun n =>
    (packetAverageMass φ)⁻¹ • packetAverageOutput φ N f (-(n : ℤ)) n
  have hmem (n : ℕ) := hbound N f (-(n : ℤ)) n hN (symmetric_scales_order n)
  have hmeas := (measurable_projection_selector f hN).aestronglyMeasurable (μ := volume)
  rw [eLpNorm_norm _ hmeas]
  refine eLpNorm_le_of_pointwise_tendsto (F := F)
    (fun n => ((hmem n).1.const_smul (packetAverageMass φ)⁻¹).aestronglyMeasurable)
    hmeas (fun x => ?_) (fun n => ?_)
  · simpa only [F, Pi.smul_apply, smul_smul, inv_mul_cancel₀ hm.ne', one_smul] using
      (tendsto_packetAverageOutput hB hs hI hm N f x).const_smul (packetAverageMass φ)⁻¹
  · calc
      eLpNorm (F n) (ENNReal.ofReal p) volume =
          ENNReal.ofReal (packetAverageMass φ)⁻¹ *
            eLpNorm (packetAverageOutput φ N f (-(n : ℤ)) n) (ENNReal.ofReal p) volume := by
        change eLpNorm ((packetAverageMass φ)⁻¹ • packetAverageOutput φ N f (-(n : ℤ)) n)
          (ENNReal.ofReal p) volume = _
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]
      _ ≤ ENNReal.ofReal (packetAverageMass φ)⁻¹ *
            (ENNReal.ofReal C * eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume) := by
        gcongr
        exact (hmem n).2
      _ = ENNReal.ofReal (C / packetAverageMass φ) *
            eLpNorm (f : ℝ → ℂ) (ENNReal.ofReal p) volume := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hm.le), div_eq_inv_mul]

/-- On equal values the earlier cutoff is retained. -/
private def maximizingCutoff (f : SchwartzMap ℝ ℂ) (r : ℕ → ℚ) : ℕ → ℝ → ℝ
  | 0, _ => r 0
  | n + 1, x =>
    if ‖halfLineProjection f (maximizingCutoff f r n x) x‖ <
        ‖halfLineProjection f (r (n + 1)) x‖ then
      r (n + 1)
    else maximizingCutoff f r n x

private theorem measurable_maximizingCutoff (f : SchwartzMap ℝ ℂ) (r : ℕ → ℚ) :
    ∀ n, Measurable (maximizingCutoff f r n) := by
  intro n
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [maximizingCutoff]
    exact Measurable.ite
      (measurableSet_lt (measurable_projection_selector f ih).norm
        (measurable_projection_selector f measurable_const).norm)
      measurable_const ih

private def prefixProjectionNorm (f : SchwartzMap ℝ ℂ) (r : ℕ → ℚ) (n : ℕ) (x : ℝ) : ℝ :=
  ‖halfLineProjection f (maximizingCutoff f r n x) x‖

private theorem prefixProjectionNorm_succ (f : SchwartzMap ℝ ℂ) (r : ℕ → ℚ) (n : ℕ) (x : ℝ) :
    prefixProjectionNorm f r (n + 1) x =
      max (prefixProjectionNorm f r n x) ‖halfLineProjection f (r (n + 1)) x‖ := by
  unfold prefixProjectionNorm
  simp only [maximizingCutoff]
  split
  next h => rw [max_eq_right h.le]
  next h => rw [max_eq_left (le_of_not_gt h)]

private theorem norm_projection_enumerated_le (f : SchwartzMap ℝ ℂ) (r : ℕ → ℚ) (n : ℕ) (x : ℝ) :
    ‖halfLineProjection f (r n) x‖ ≤ prefixProjectionNorm f r n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => rw [prefixProjectionNorm_succ]; exact le_max_right _ _

private theorem tendsto_prefixProjectionNorm (f : SchwartzMap ℝ ℂ) {r : ℕ → ℚ}
    (hr : Function.Surjective r) (x : ℝ) :
    Tendsto (fun n => prefixProjectionNorm f r n x) atTop (𝓝 (maximalHalfLineProjection f x)) := by
  have hmon : Monotone (fun n => prefixProjectionNorm f r n x) :=
    monotone_nat_of_le_succ fun n => by rw [prefixProjectionNorm_succ]; exact le_max_left _ _
  have hbdd : BddAbove (range (fun u => ‖halfLineProjection f u x‖)) :=
    ⟨_, by rintro _ ⟨u, rfl⟩; exact norm_projection_le f u x⟩
  have hbdd' : BddAbove (range (fun n => prefixProjectionNorm f r n x)) :=
    ⟨_, by rintro _ ⟨n, rfl⟩; exact norm_projection_le f _ x⟩
  suffices heq : (⨆ n, prefixProjectionNorm f r n x) = maximalHalfLineProjection f x by
    exact heq ▸ tendsto_atTop_ciSup hmon hbdd'
  unfold maximalHalfLineProjection
  apply le_antisymm
  · exact ciSup_le fun n => le_ciSup hbdd (maximizingCutoff f r n x)
  · apply ciSup_le
    intro u
    refine Rat.denseRange_cast.induction_on u
      (isClosed_le (continuous_projection_cutoff f x).norm continuous_const) ?_
    intro q
    obtain ⟨n, rfl⟩ := hr q
    exact (norm_projection_enumerated_le f r n x).trans (le_ciSup hbdd' n)

theorem halfLineProjection_bound_conditional
    (hex : AdmissibleProfileExists) (hbound : PacketAverageBound)
    (hprofile : PacketAverageProfile) : HalfLineProjectionBound := by
  obtain ⟨φ, hφ⟩ := hex
  intro p hp
  obtain ⟨C, hC, hC_bound⟩ := hbound φ hφ p hp
  have hm := (hprofile φ hφ).2.2.2
  refine ⟨C / packetAverageMass φ, div_pos hC hm, ?_⟩
  intro f
  obtain ⟨r, hr⟩ := exists_surjective_nat ℚ
  have hpre (n : ℕ) : Measurable (prefixProjectionNorm f r n) :=
    (measurable_projection_selector f (measurable_maximizingCutoff f r n)).norm
  have hlim := tendsto_prefixProjectionNorm f hr
  have hmeas := measurable_of_tendsto_metrizable hpre (tendsto_pi_nhds.mpr hlim)
  have hnorm := eLpNorm_le_of_pointwise_tendsto
    (fun n => (hpre n).aestronglyMeasurable) hmeas.aestronglyMeasurable hlim
    (fun n => projection_selector_bound hφ hprofile hC_bound f (measurable_maximizingCutoff f r n))
  refine ⟨hmeas, hnorm.trans_lt ?_, hnorm⟩
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp _ volume).eLpNorm_lt_top

end

end FourierAN06.TimeFrequency

noncomputable def _root_.«FourierAN06».«TimeFrequency».«halfLineProjection» : _root_.«Specs».«FourierAN06».«TimeFrequency».«HalfLineProjectionType» :=
  @_root_.«FourierAN06».«TimeFrequency».«halfLineProjection_conditional»
theorem _root_.«FourierAN06».«TimeFrequency».«halfLineProjection_bound» : _root_.«Specs».«FourierAN06».«TimeFrequency».«HalfLineProjectionBound» :=
  @_root_.«FourierAN06».«TimeFrequency».«halfLineProjection_bound_conditional» (@_root_.«FourierAN06».«TimeFrequency».«admissibleProfile_exists») (@_root_.«FourierAN06».«TimeFrequency».«packetAverage_bound») (@_root_.«FourierAN06».«TimeFrequency».«packetAverage_profile»)
noncomputable def _root_.«FourierAN06».«TimeFrequency».«maximalHalfLineProjection» : _root_.«Specs».«FourierAN06».«TimeFrequency».«MaximalHalfLineProjectionType» :=
  @_root_.«FourierAN06».«TimeFrequency».«maximalHalfLineProjection_conditional»

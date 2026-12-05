import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.CircleMaximal
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.HalfLineProjection
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.DirichletSums
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.PSeries

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.HalfLineProjection
/-! Transfer from the real line using a Schwartz window whose Fourier support has radius
`1/8`. The half-integer endpoints of each symmetric cutoff lie between the translated
supports. -/

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal FourierTransform Topology BigOperators

set_option autoImplicit false

noncomputable section

namespace FourierAN06.TimeFrequency

open Specs.FourierAN06.TimeFrequency

def maximalCirclePartialSum_conditional : MaximalCirclePartialSumType := maximalCirclePartialSum

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev CircleOne := AddCircle (1 : ℝ)
private abbrev haar : Measure CircleOne := AddCircle.haarAddCircle

private theorem partialSum_eq (N : ℕ) (f : CircleOne → ℂ) :
    AN06.Fourier.DirichletSumsSpec.partialSum N f = AN06.Fourier.partialSum N f := rfl

private theorem continuous_partialSum (N : ℕ) (f : CircleOne → ℂ) :
    Continuous (AN06.Fourier.DirichletSumsSpec.partialSum N f) := by
  unfold AN06.Fourier.DirichletSumsSpec.partialSum
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (map_continuous (fourier k))

private theorem measurable_circleMaximal (f : CircleOne → ℂ) :
    Measurable (maximalCirclePartialSum f) :=
  Measurable.iSup fun N => (continuous_partialSum N f).measurable.enorm

private theorem fourierInv_real_apply (F : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ F x = ∫ η : ℝ, Real.fourierChar (η * x) • F η := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq]
  simp

private theorem integral_char_smul_integrable {F : ℝ → ℂ} (hF : Integrable F) (x : ℝ) :
    Integrable (fun η : ℝ => Real.fourierChar (η * x) • F η) := by
  simp only [Circle.smul_def]
  refine hF.bdd_smul (𝕜 := ℂ) 1 ?_ ?_
  · exact ((continuous_subtype_val.comp Real.continuous_fourierChar).comp
      (continuous_id.mul continuous_const)).aestronglyMeasurable
  · exact ae_of_all _ fun η => (Circle.norm_coe _).le

private def spectralBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩

private def bumpSpectrum : SchwartzMap ℝ ℂ :=
  (spectralBump.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp spectralBump.contDiff)

private theorem bumpSpectrum_apply (η : ℝ) :
    bumpSpectrum η = (spectralBump η : ℂ) := rfl

private theorem bumpSpectrum_zero {η : ℝ} (hη : 1 / 8 ≤ |η|) : bumpSpectrum η = 0 := by
  rw [bumpSpectrum_apply, spectralBump.zero_of_le_dist (by simpa [spectralBump, Real.dist_eq] using hη)]
  simp

private def circleWindow : SchwartzMap ℝ ℂ := 𝓕⁻ bumpSpectrum

-- The frequency bump is nonnegative. On the fundamental interval, the real
-- part of each phase on its support is at least one half.
private theorem circleWindow_lower :
    ∃ a : ℝ, 0 < a ∧ ∀ x ∈ Ioc (0 : ℝ) 1, a ≤ ‖circleWindow x‖ := by
  have hb0 : spectralBump 0 = 1 :=
    spectralBump.one_of_mem_closedBall (by simp [spectralBump])
  have hpos : 0 < ∫ η : ℝ, spectralBump η :=
    (spectralBump.contDiff (n := 0)).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      spectralBump.hasCompactSupport (fun _ => spectralBump.nonneg)
      (by rw [hb0]; norm_num)
  refine ⟨(1 / 2 : ℝ) * (∫ η : ℝ, spectralBump η), by positivity, fun x hx => ?_⟩
  apply le_trans ?_ (Complex.re_le_norm _)
  rw [circleWindow, SchwartzMap.fourierInv_coe, fourierInv_real_apply]
  change _ ≤ RCLike.re (∫ η : ℝ, Real.fourierChar (η * x) • bumpSpectrum η)
  rw [← integral_re (integral_char_smul_integrable bumpSpectrum.integrable x), ← integral_const_mul]
  apply integral_mono
  · exact ((spectralBump.contDiff (n := 0)).continuous.integrable_of_hasCompactSupport
      spectralBump.hasCompactSupport).const_mul _
  · exact (integral_char_smul_integrable bumpSpectrum.integrable x).re
  intro η
  change (1 / 2 : ℝ) * spectralBump η ≤
    (Real.fourierChar (η * x) • bumpSpectrum η).re
  by_cases hη : 1 / 8 ≤ |η|
  · have hz : spectralBump η = 0 :=
      spectralBump.zero_of_le_dist (by simpa [spectralBump, Real.dist_eq] using hη)
    simp [bumpSpectrum_apply, hz]
  simp only [Circle.smul_def, smul_eq_mul, bumpSpectrum_apply, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Real.fourierChar_apply,
    Complex.exp_ofReal_mul_I_re]
  apply mul_le_mul_of_nonneg_right _ spectralBump.nonneg
  have hsmall : |2 * Real.pi * (η * x)| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      abs_mul, abs_of_nonneg hx.1.le]
    calc
      2 * Real.pi * (|η| * x) ≤ 2 * Real.pi * ((1 / 8) * 1) := by
        gcongr
        · exact hx.1.le
        · exact (lt_of_not_ge hη).le
        · exact hx.2
      _ ≤ Real.pi / 3 := by linarith [Real.pi_pos]
  rw [← Real.cos_abs, ← Real.cos_pi_div_three]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hsmall

private def shiftedSpectrum (k : ℤ) : SchwartzMap ℝ ℂ :=
  bumpSpectrum.compSubConstCLM ℂ (k : ℝ)

private theorem shiftedSpectrum_apply (k : ℤ) (η : ℝ) :
    shiftedSpectrum k η = bumpSpectrum (η - k) := rfl

private theorem inverse_shiftedSpectrum (k : ℤ) (x : ℝ) :
    (𝓕⁻ (shiftedSpectrum k)) x = circleWindow x * fourier k (x : CircleOne) := by
  rw [SchwartzMap.fourierInv_coe, fourierInv_real_apply, circleWindow,
    SchwartzMap.fourierInv_coe, fourierInv_real_apply, ← integral_mul_const]
  rw [← integral_add_right_eq_self
    (fun η : ℝ => Real.fourierChar (η * x) • shiftedSpectrum k η) (k : ℝ)]
  apply integral_congr_ae
  filter_upwards with η
  simp only [shiftedSpectrum_apply, add_sub_cancel_right, add_mul,
    AddChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul, smul_eq_mul]
  have hmode : (Real.fourierChar ((k : ℝ) * x) : ℂ) = fourier k (x : CircleOne) := by
    rw [Real.fourierChar_apply, fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [hmode]
  ring

private def polynomialLift (c : ℤ →₀ ℂ) : SchwartzMap ℝ ℂ :=
  𝓕⁻ (∑ k ∈ c.support, c k • shiftedSpectrum k)

private theorem polynomialLift_apply (c : ℤ →₀ ℂ) (x : ℝ) :
    polynomialLift c x = circleWindow x * P102.Periodic.synthesis 1 c (x : CircleOne) := by
  unfold polynomialLift
  rw [fourierInv_sum]
  rw [P102.Periodic.synth_sum, Finset.mul_sum]
  simp only [fourierInv_smul, sum_apply, smul_apply, inverse_shiftedSpectrum,
    smul_eq_mul, P102.Periodic.mode]
  apply Finset.sum_congr rfl
  intro k _
  ring

private def upperCutoff (N : ℕ) : ℝ := N + 1 / 2
private def lowerCutoff (N : ℕ) : ℝ := -(N : ℝ) - 1 / 2

private theorem truncatedShift (k : ℤ) (u x : ℝ) (h : (k : ℝ) + 1 / 8 ≤ u ∨ u ≤ k - 1 / 8) :
    (∫ η in Iio u, Real.fourierChar (η * x) • shiftedSpectrum k η) =
      if (k : ℝ) < u then (𝓕⁻ (shiftedSpectrum k)) x else 0 := by
  rcases h with h | h
  · rw [ite_eq_left (by linarith), SchwartzMap.fourierInv_coe, fourierInv_real_apply]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro η hη
    have : u ≤ η := not_lt.mp hη
    rw [shiftedSpectrum_apply, bumpSpectrum_zero (by rw [abs_of_nonneg (by linarith)]; linarith),
      smul_zero]
  · rw [ite_eq_right (by linarith)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro η hη
    have : η < u := hη
    rw [shiftedSpectrum_apply,
      bumpSpectrum_zero (by rw [abs_of_nonpos (by linarith)]; linarith), smul_zero]


private theorem polynomialLift_halfLine (c : ℤ →₀ ℂ) (u x : ℝ)
    (hu : ∀ k : ℤ, (k : ℝ) + 1 / 8 ≤ u ∨ u ≤ k - 1 / 8) :
    Specs.FourierAN06.TimeFrequency.halfLineProjection (polynomialLift c) u x =
      ∑ k ∈ c.support, if (k : ℝ) < u then
        c k * (circleWindow x * fourier k (x : CircleOne)) else 0 := by
  classical
  unfold Specs.FourierAN06.TimeFrequency.halfLineProjection
  rw [← SchwartzMap.fourier_coe, polynomialLift, fourier_fourierInv_eq]
  simp only [sum_apply, smul_apply, Circle.smul_def, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    simp only [mul_left_comm _ (c k)]
    rw [integral_const_mul]
    have hs := truncatedShift k u x (hu k)
    simp only [Circle.smul_def, smul_eq_mul, inverse_shiftedSpectrum] at hs
    rw [hs]
    split_ifs <;> simp
  · intro k _
    have h := (integral_char_smul_integrable (shiftedSpectrum k).integrable x).integrableOn (s := Iio u)
    simpa only [Circle.smul_def, smul_eq_mul, mul_left_comm _ (c k)] using h.const_mul (c k)

private theorem cutoff_separation (m k : ℤ) :
    (k : ℝ) + 1 / 8 ≤ (m : ℝ) + 1 / 2 ∨ (m : ℝ) + 1 / 2 ≤ k - 1 / 8 := by
  rcases le_or_gt k m with h | h
  · left
    have h' : (k : ℝ) ≤ m := by exact_mod_cast h
    linarith
  · right
    have h' : (m : ℝ) + 1 ≤ k := by exact_mod_cast (show m + 1 ≤ k by omega)
    linarith

private theorem cast_lt_half (k m : ℤ) : (k : ℝ) < (m : ℝ) + 1 / 2 ↔ k ≤ m := by
  constructor
  · intro h
    by_contra! h'
    have hc : (m : ℝ) + 1 ≤ k := by exact_mod_cast (show m + 1 ≤ k by omega)
    linarith
  · intro h
    have hc : (k : ℝ) ≤ m := by exact_mod_cast h
    linarith

-- The two half-line projections retain exactly the translated bumps with
-- integer centers between `-N` and `N`.
private theorem polynomialLift_projection (c : ℤ →₀ ℂ) (N : ℕ) (x : ℝ) :
    Specs.FourierAN06.TimeFrequency.halfLineProjection (polynomialLift c) (upperCutoff N) x -
        Specs.FourierAN06.TimeFrequency.halfLineProjection (polynomialLift c) (lowerCutoff N) x =
      circleWindow x * AN06.Fourier.DirichletSumsSpec.partialSum N
        (P102.Periodic.synthesis 1 c) (x : CircleOne) := by
  classical
  have hl : lowerCutoff N = ((-(N : ℤ) - 1 : ℤ) : ℝ) + 1 / 2 := by
    simp only [lowerCutoff, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    ring
  have hu : upperCutoff N = ((N : ℤ) : ℝ) + 1 / 2 := by simp [upperCutoff]
  rw [hl, hu, polynomialLift_halfLine _ _ _ (cutoff_separation (N : ℤ)),
    polynomialLift_halfLine _ _ _ (cutoff_separation (-(N : ℤ) - 1))]
  simp only [cast_lt_half, ← Finset.sum_sub_distrib]
  rw [partialSum_eq]
  change _ = circleWindow x * ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    P102.Periodic.coefficient 1 (P102.Periodic.synthesis 1 c) k * fourier k (x : CircleOne)
  simp only [P102.Periodic.coefficient_synthesis, Finset.mul_sum]
  let s := Finset.Icc (-(N : ℤ)) (N : ℤ)
  calc
    _ = ∑ k ∈ c.support, if k ∈ s then
        circleWindow x * (c k * fourier k (x : CircleOne)) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [s, Finset.mem_Icc]
      split_ifs <;> first | omega | ring
    _ = ∑ k ∈ s, circleWindow x * (c k * fourier k (x : CircleOne)) := by
      rw [← Finset.sum_filter]
      apply Finset.sum_subset (fun k hk => (Finset.mem_filter.mp hk).2)
      intro k hks hk
      have hzero : c k = 0 := by
        apply Finsupp.notMem_support_iff.mp
        exact fun hmem => hk (Finset.mem_filter.mpr ⟨hmem, hks⟩)
      simp [hzero]

private theorem norm_halfLineProjection_le_maximal (f : SchwartzMap ℝ ℂ) (u x : ℝ) :
    ‖Specs.FourierAN06.TimeFrequency.halfLineProjection f u x‖ ≤ Specs.FourierAN06.TimeFrequency.maximalHalfLineProjection f x := by
  apply le_ciSup _ u
  refine ⟨∫ η : ℝ, ‖𝓕 (f : ℝ → ℂ) η‖, ?_⟩
  rintro _ ⟨v, rfl⟩
  unfold Specs.FourierAN06.TimeFrequency.halfLineProjection
  have hf : Integrable (𝓕 (f : ℝ → ℂ)) := (𝓕 f).integrable
  calc
    _ ≤ ∫ η in Iio v, ‖Real.fourierChar (η * x) • 𝓕 (f : ℝ → ℂ) η‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ η in Iio v, ‖𝓕 (f : ℝ → ℂ) η‖ := by simp
    _ ≤ _ := setIntegral_le_integral hf.norm (ae_of_all _ fun _ => norm_nonneg _)

private theorem maximalHalfLine_nonneg (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    0 ≤ Specs.FourierAN06.TimeFrequency.maximalHalfLineProjection f x :=
  (norm_nonneg _).trans (norm_halfLineProjection_le_maximal f 0 x)

private theorem window_mul_maximal_le (c : ℤ →₀ ℂ) (x : ℝ) :
    ‖circleWindow x‖ₑ *
      maximalCirclePartialSum (P102.Periodic.synthesis 1 c) (x : CircleOne) ≤
        ENNReal.ofReal (2 * Specs.FourierAN06.TimeFrequency.maximalHalfLineProjection (polynomialLift c) x) := by
  unfold maximalCirclePartialSum
  rw [ENNReal.mul_iSup]
  apply iSup_le
  intro N
  rw [← enorm_mul, ← polynomialLift_projection]
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := norm_halfLineProjection_le_maximal (polynomialLift c) (upperCutoff N) x
  have h₂ := norm_halfLineProjection_le_maximal (polynomialLift c) (lowerCutoff N) x
  linarith [norm_sub_le (Specs.FourierAN06.TimeFrequency.halfLineProjection (polynomialLift c) (upperCutoff N) x)
    (Specs.FourierAN06.TimeFrequency.halfLineProjection (polynomialLift c) (lowerCutoff N) x)]


private theorem eLpNorm_ofReal_pow {α E : Type*} [MeasurableSpace α] [TopologicalSpace E]
    [ENorm E] {f : α → E} {μ : Measure α} {p : ℝ} (hp : 0 < p)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

private theorem periodOne_lintegral (k : ℤ) (F : CircleOne → ℝ≥0∞) :
    (∫⁻ x in Ioc (k : ℝ) (k + 1), F (x : CircleOne)) = ∫⁻ z, F z ∂haar := by
  simpa [AddCircle.volume_eq_smul_haarAddCircle (T := 1)] using
    AddCircle.lintegral_preimage 1 (k : ℝ) F

private def cellWeight (k : ℤ) : ℝ := 1 / (1 + |(k : ℝ)|) ^ 2

private theorem cellWeight_summable : Summable cellWeight := by
  have h : Summable (fun n : ℕ => 1 / |(n : ℝ) + 1| ^ (2 : ℕ)) := by
    simpa only [Real.rpow_two] using (Real.summable_one_div_nat_add_rpow 1 2).2 (by norm_num)
  have hs (n : ℕ) : |(n : ℝ) + 1| = 1 + (n : ℝ) := by
    rw [abs_of_nonneg (by positivity), add_comm]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa only [cellWeight, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      hs] using h
  · simpa only [cellWeight, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), hs] using h

private theorem circleWindow_decay :
    ∃ D : ℝ, 0 < D ∧ ∀ x : ℝ, (1 + |x|) ^ 2 * ‖circleWindow x‖ ≤ D := by
  let B := (2 : ℝ) ^ (2 : ℕ) * ((Finset.Iic (2, 0)).sup (fun m =>
    SchwartzMap.seminorm ℝ m.1 m.2)) circleWindow
  have hb (x : ℝ) : (1 + |x|) ^ 2 * ‖circleWindow x‖ ≤ B := by
    simpa [B, Real.norm_eq_abs] using circleWindow.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (2, 0)) (k := 2) (n := 0) le_rfl le_rfl x
  exact ⟨max 1 B, zero_lt_one.trans_le (le_max_left ..),
    fun x => (hb x).trans (le_max_right ..)⟩

private theorem circleWindow_cell (D : ℝ)
    (hdecay : ∀ x : ℝ, (1 + |x|) ^ 2 * ‖circleWindow x‖ ≤ D)
    (k : ℤ) (x : ℝ) (hx : x ∈ Ioc (k : ℝ) (k + 1)) :
    ‖circleWindow x‖ ≤ (4 * D) * cellWeight k := by
  have hxk : |(k : ℝ) - x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have htriangle : |(k : ℝ)| ≤ |x| + |(k : ℝ) - x| := by
    have h := abs_add_le x ((k : ℝ) - x)
    rwa [show x + ((k : ℝ) - x) = k by ring] at h
  have hbase : 1 + |(k : ℝ)| ≤ 2 * (1 + |x|) := by linarith [abs_nonneg x]
  rw [cellWeight, mul_one_div, le_div_iff₀ (by positivity)]
  calc
    ‖circleWindow x‖ * (1 + |(k : ℝ)|) ^ 2 ≤ ‖circleWindow x‖ * (2 * (1 + |x|)) ^ 2 := by
      gcongr
    _ = 4 * ((1 + |x|) ^ 2 * ‖circleWindow x‖) := by ring
    _ ≤ 4 * D := by gcongr; exact hdecay x

/-- Integrating against the window on the real line costs a fixed factor on the circle. -/
private theorem polynomialLift_power_bound (p : ℝ) (hp : 1 < p) :
    ∃ B : ℝ≥0∞, 0 < B ∧ B < ∞ ∧ ∀ c : ℤ →₀ ℂ,
      (∫⁻ x, ‖polynomialLift c x‖ₑ ^ p) ≤
        B * ∫⁻ z, ‖P102.Periodic.synthesis 1 c z‖ₑ ^ p ∂haar := by
  obtain ⟨D, hD, hdecay⟩ := circleWindow_decay
  let w : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (cellWeight k)
  let A : ℝ≥0∞ := ENNReal.ofReal (4 * D) ^ p
  have hA : 0 < A := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
  have hw0 : (0 : ℝ≥0∞) < w 0 := by simp [w, cellWeight]
  have hsum_pos : 0 < ∑' k, w k :=
    hw0.trans_le (ENNReal.le_tsum 0)
  have hsum_top : (∑' k, w k) < ∞ := cellWeight_summable.tsum_ofReal_lt_top
  refine ⟨(∑' k, w k) * A, by positivity, ENNReal.mul_lt_top hsum_top
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top), fun c => ?_⟩
  let F : CircleOne → ℝ≥0∞ := fun z => ‖P102.Periodic.synthesis 1 c z‖ₑ ^ p
  have hw_le (k : ℤ) : w k ≤ 1 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    apply ENNReal.ofReal_le_ofReal
    rw [cellWeight, div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith [abs_nonneg (k : ℝ)])
  have hcell (k : ℤ) (x : ℝ) (hx : x ∈ Ioc (k : ℝ) (k + 1)) :
      ‖polynomialLift c x‖ₑ ^ p ≤ (w k * A) * F (x : CircleOne) := by
    have hb := ENNReal.ofReal_le_ofReal (circleWindow_cell D hdecay k x hx)
    rw [ofReal_norm, ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * D)] at hb
    rw [polynomialLift_apply, enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by linarith)]
    refine mul_le_mul' ?_ le_rfl
    calc
      ‖circleWindow x‖ₑ ^ p ≤ (ENNReal.ofReal (4 * D) * w k) ^ p :=
        ENNReal.rpow_le_rpow hb (by linarith)
      _ = A * w k ^ p := ENNReal.mul_rpow_of_nonneg _ _ (by linarith)
      _ ≤ A * w k := mul_le_mul' le_rfl (by
        simpa using ENNReal.rpow_le_rpow_of_exponent_ge (hw_le k) hp.le)
      _ = w k * A := mul_comm _ _
  rw [← setLIntegral_univ, ← iUnion_Ioc_intCast ℝ,
    lintegral_iUnion (fun _ => measurableSet_Ioc) (pairwise_disjoint_Ioc_intCast ℝ)]
  calc
    _ ≤ ∑' k, (w k * A) * ∫⁻ z, F z ∂haar := by
      apply ENNReal.tsum_le_tsum
      intro k
      rw [← periodOne_lintegral k F, ← lintegral_const_mul']
      · exact setLIntegral_mono' measurableSet_Ioc (hcell k)
      · exact (ENNReal.mul_lt_top (lt_of_le_of_lt (hw_le k) ENNReal.one_lt_top)
          (ENNReal.rpow_lt_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top)).ne
    _ = _ := by simp only [ENNReal.tsum_mul_right, F]

private theorem polynomial_circle_power_bound (h : HalfLineProjectionBound)
    (p : ℝ) (hp : 1 < p) :
    ∃ K : ℝ≥0∞, 0 < K ∧ K < ∞ ∧ ∀ c : ℤ →₀ ℂ,
      (∫⁻ z, maximalCirclePartialSum (P102.Periodic.synthesis 1 c) z ^ p ∂haar) ≤
        K * ∫⁻ z, ‖P102.Periodic.synthesis 1 c z‖ₑ ^ p ∂haar := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C, hC, hbound⟩ := h p hp
  obtain ⟨a, ha, hlower⟩ := circleWindow_lower
  obtain ⟨B, hB, hBtop, hLift⟩ := polynomialLift_power_bound p hp
  let L : ℝ≥0∞ := ENNReal.ofReal a ^ p
  let A : ℝ≥0∞ := ENNReal.ofReal (2 * C) ^ p
  have hL : 0 < L := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr ha) ENNReal.ofReal_ne_top
  have hLtop : L < ∞ := ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  have hA : 0 < A := ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top
  have hAtop : A < ∞ := ENNReal.rpow_lt_top_of_nonneg hp0.le ENNReal.ofReal_ne_top
  refine ⟨L⁻¹ * (A * B), ?_, ?_, fun c => ?_⟩
  · have : 0 < L⁻¹ := ENNReal.inv_pos.mpr hLtop.ne
    positivity
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hL) (ENNReal.mul_lt_top hAtop hBtop)
  let q := P102.Periodic.synthesis 1 c
  let f := polynomialLift c
  let M := Specs.FourierAN06.TimeFrequency.maximalHalfLineProjection f
  obtain ⟨hM, _, hMf⟩ := hbound f
  have hnorm := ENNReal.rpow_le_rpow hMf hp0.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    eLpNorm_ofReal_pow hp0 hM.aestronglyMeasurable,
    eLpNorm_ofReal_pow hp0 f.continuous.aestronglyMeasurable] at hnorm
  have hlocal (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      L * maximalCirclePartialSum q (x : CircleOne) ^ p ≤ ENNReal.ofReal 2 ^ p * ‖M x‖ₑ ^ p := by
    have ha' : ENNReal.ofReal a ≤ ‖circleWindow x‖ₑ := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hlower x hx)
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    apply ENNReal.rpow_le_rpow _ hp0.le
    calc
      _ ≤ ‖circleWindow x‖ₑ * maximalCirclePartialSum q (x : CircleOne) :=
        mul_le_mul' ha' le_rfl
      _ ≤ ENNReal.ofReal (2 * M x) := window_mul_maximal_le c x
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ← ofReal_norm,
          Real.norm_eq_abs, abs_of_nonneg (maximalHalfLine_nonneg f x)]
  have hpower :
      L * (∫⁻ z, maximalCirclePartialSum q z ^ p ∂haar) ≤ A * B * ∫⁻ z, ‖q z‖ₑ ^ p ∂haar := by
    calc
      _ = ∫⁻ x in Ioc (0 : ℝ) 1, L * maximalCirclePartialSum q (x : CircleOne) ^ p := by
        rw [lintegral_const_mul' _ _ hLtop.ne]
        congr 1
        simpa using (periodOne_lintegral 0 (fun z => maximalCirclePartialSum q z ^ p)).symm
      _ ≤ ∫⁻ x in Ioc (0 : ℝ) 1, ENNReal.ofReal 2 ^ p * ‖M x‖ₑ ^ p :=
        setLIntegral_mono' measurableSet_Ioc hlocal
      _ ≤ ∫⁻ x, ENNReal.ofReal 2 ^ p * ‖M x‖ₑ ^ p := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal 2 ^ p * ∫⁻ x, ‖M x‖ₑ ^ p :=
        lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
      _ ≤ ENNReal.ofReal 2 ^ p * (ENNReal.ofReal C ^ p * ∫⁻ x, ‖f x‖ₑ ^ p) :=
        mul_le_mul' le_rfl hnorm
      _ = A * (∫⁻ x, ‖f x‖ₑ ^ p) := by
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul' le_rfl (hLift c)
  have hc := mul_le_mul' (le_refl L⁻¹) hpower
  rw [← mul_assoc, ENNReal.inv_mul_cancel hL.ne' hLtop.ne, one_mul] at hc
  simpa [mul_assoc, f, q] using hc


private theorem polynomial_approximation (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (f : CircleOne → ℂ) (hf : MemLp f p haar) :
    ∃ c : ℕ → ℤ →₀ ℂ,
      Tendsto (fun j => eLpNorm (⇑(P102.Periodic.synthesis 1 (c j)) - f) p haar)
        atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (P102.Periodic.synthesis 1 (c j) : CircleOne → ℂ) p haar)
        atTop (𝓝 (eLpNorm f p haar)) := by
  let S := Submodule.span ℂ (range (fourierLp (T := 1) p))
  have hcl : hf.toLp f ∈ closure (S : Set (Lp ℂ p haar)) := by
    rw [← Submodule.topologicalClosure_coe, show S.topologicalClosure = ⊤ from
      span_fourierLp_closure_eq_top hp]
    exact Submodule.mem_top
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  choose c hc using fun n => Finsupp.mem_span_range_iff_exists_finsupp.mp (hs n)
  let Q (n : ℕ) := P102.Periodic.synthesis 1 (c n)
  have hQ (n : ℕ) : ContinuousMap.toLp p haar ℂ (Q n) = s n := by
    change ContinuousMap.toLp p haar ℂ (P102.Periodic.synthesis 1 (c n)) = s n
    rw [← hc n, P102.Periodic.synthesis, Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, map_sum]
    simp only [map_smul, P102.Periodic.mode, fourierLp]
  have hrep (n : ℕ) : (s n : CircleOne → ℂ) =ᵐ[haar] Q n := by
    rw [← hQ n]
    exact ContinuousMap.coeFn_toLp haar (Q n)
  refine ⟨c, ?_, ?_⟩
  · refine (tendsto_iff_edist_tendsto_0.mp hlim).congr fun n => ?_
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae ((hrep n).sub hf.coeFn_toLp)
  · rw [← Lp.enorm_toLp hf]
    exact hlim.enorm.congr fun n => (Lp.enorm_def (s n)).trans (eLpNorm_congr_ae (hrep n))

private theorem fourierCoeff_enorm_bound (f : CircleOne → ℂ) (hf : Integrable f haar) (k : ℤ) :
    ‖fourierCoeff f k‖ₑ ≤ eLpNorm f 1 haar := by
  rw [eLpNorm_one_eq_lintegral_enorm hf.aestronglyMeasurable, ← ofReal_integral_norm_eq_lintegral_enorm hf,
    ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  unfold fourierCoeff
  apply norm_integral_le_of_norm_le hf.norm
  filter_upwards with x
  rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]

private theorem tendsto_circlePartialSum {r : ℝ≥0∞} (hr : 1 ≤ r)
    (f : CircleOne → ℂ) (hf : MemLp f r haar) (g : ℕ → CircleOne → ℂ)
    (hg : ∀ j, MemLp (g j) r haar)
    (hlim : Tendsto (fun j => eLpNorm (g j - f) r haar) atTop (𝓝 0))
    (N : ℕ) (x : CircleOne) :
    Tendsto (fun j => AN06.Fourier.DirichletSumsSpec.partialSum N (g j) x) atTop
      (𝓝 (AN06.Fourier.DirichletSumsSpec.partialSum N f x)) := by
  simp only [partialSum_eq, AN06.Fourier.partialSum, P102.Periodic.partialSum,
    P102.Periodic.coefficient_eq_fourierCoeff]
  apply tendsto_finsetSum
  intro k _
  apply Tendsto.mul_const
  apply tendsto_iff_enorm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x := (0 : ℝ≥0∞))) hlim (Eventually.of_forall fun _ => bot_le) ?_
  apply Eventually.of_forall
  intro j
  have hsub := ((hg j).sub hf).integrable hr
  have hc : fourierCoeff (g j) k - fourierCoeff f k = fourierCoeff (g j - f) k := by
    apply sub_eq_of_eq_add
    simpa using congrFun (fourierCoeff.add hsub (hf.integrable hr)) k
  rw [hc]
  exact (fourierCoeff_enorm_bound _ hsub k).trans (eLpNorm_le_eLpNorm_of_exponent_le hr)

-- Each fixed partial sum converges pointwise under Lᵖ approximation because
-- its finitely many Fourier coefficients are continuous in L¹.
private theorem circleMaximal_power_bound (h : HalfLineProjectionBound)
    (p : ℝ) (hp : 1 < p) :
    ∃ K : ℝ≥0∞, 0 < K ∧ K < ∞ ∧ ∀ f : CircleOne → ℂ,
      MemLp f (ENNReal.ofReal p) haar →
      (∫⁻ z, maximalCirclePartialSum f z ^ p ∂haar) ≤ K * ∫⁻ z, ‖f z‖ₑ ^ p ∂haar := by
  have hp0 : 0 < p := by linarith
  let r := ENNReal.ofReal p
  have hr : 1 ≤ r := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  let _ : Fact (1 ≤ r) := ⟨hr⟩
  obtain ⟨K, hK, hKtop, hpoly⟩ := polynomial_circle_power_bound h p hp
  refine ⟨K, hK, hKtop, fun f hf => ?_⟩
  obtain ⟨c, hsub, hnorm⟩ := polynomial_approximation r ENNReal.ofReal_ne_top f hf
  let q (j : ℕ) := P102.Periodic.synthesis 1 (c j)
  have hq (j : ℕ) : MemLp (q j) r haar := ContinuousMap.memLp haar ℂ (q j)
  have hconv (N : ℕ) (x : CircleOne) :=
    tendsto_circlePartialSum hr f hf (fun j => q j) hq hsub N x
  have hright :
      Tendsto (fun j => K * ∫⁻ z, ‖q j z‖ₑ ^ p ∂haar) atTop
        (𝓝 (K * ∫⁻ z, ‖f z‖ₑ ^ p ∂haar)) := by
    simp_rw [← eLpNorm_ofReal_pow hp0 (hq _).aestronglyMeasurable, ← eLpNorm_ofReal_pow hp0 hf.aestronglyMeasurable]
    exact ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp hnorm)
      (Or.inr hKtop.ne)
  let F (j : ℕ) (z : CircleOne) := maximalCirclePartialSum (q j) z ^ p
  calc
    _ ≤ ∫⁻ z, liminf (fun j => F j z) atTop ∂haar := by
      apply lintegral_mono
      intro z
      apply (ENNReal.le_rpow_inv_iff hp0).mp
      unfold maximalCirclePartialSum
      apply iSup_le
      intro N
      apply (ENNReal.le_rpow_inv_iff hp0).mpr
      change _ ≤ liminf (fun j => F j z) atTop
      have ht := (ENNReal.continuous_rpow_const (y := p)).continuousAt.tendsto.comp (hconv N z).enorm
      rw [← ht.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun j =>
        ENNReal.rpow_le_rpow (le_iSup (fun m =>
          ‖AN06.Fourier.DirichletSumsSpec.partialSum m (q j) z‖ₑ) N) hp0.le)
    _ ≤ liminf (fun j => ∫⁻ z, F j z ∂haar) atTop :=
      lintegral_liminf_le' fun j => (ENNReal.continuous_rpow_const.measurable.comp
        (measurable_circleMaximal (q j))).aemeasurable
    _ ≤ _ := by
      rw [← hright.liminf_eq]
      exact liminf_le_liminf (Eventually.of_forall fun j => hpoly (c j))

theorem circleMaximal_bound_conditional (h : HalfLineProjectionBound) : CircleMaximalBound := by
  intro p hp
  have hp0 : 0 < p := by linarith
  obtain ⟨K, hK, hKtop, hpow⟩ := circleMaximal_power_bound h p hp
  have hK' : 0 < K ^ p⁻¹ := ENNReal.rpow_pos hK hKtop.ne
  have hK'top : K ^ p⁻¹ < ∞ := ENNReal.rpow_lt_top_of_nonneg (by positivity) hKtop.ne
  refine ⟨(K ^ p⁻¹).toReal, ENNReal.toReal_pos hK'.ne' hK'top.ne, fun f hf => ?_⟩
  have hm := measurable_circleMaximal f
  refine ⟨hm, ?_⟩
  apply (ENNReal.rpow_le_rpow_iff hp0).mp
  rw [ENNReal.ofReal_toReal hK'top.ne, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one,
    eLpNorm_ofReal_pow hp0 hm.aestronglyMeasurable, eLpNorm_ofReal_pow hp0 hf.aestronglyMeasurable]
  simpa only [enorm_eq_self] using hpow f hf

end FourierAN06.TimeFrequency

theorem _root_.«FourierAN06».«TimeFrequency».«circleMaximal_bound» : _root_.«Specs».«FourierAN06».«TimeFrequency».«CircleMaximalBound» :=
  @_root_.«FourierAN06».«TimeFrequency».«circleMaximal_bound_conditional» (@_root_.«FourierAN06».«TimeFrequency».«halfLineProjection_bound»)
def _root_.«FourierAN06».«TimeFrequency».«maximalCirclePartialSum» : _root_.«Specs».«FourierAN06».«TimeFrequency».«MaximalCirclePartialSumType» :=
  @_root_.«FourierAN06».«TimeFrequency».«maximalCirclePartialSum_conditional»

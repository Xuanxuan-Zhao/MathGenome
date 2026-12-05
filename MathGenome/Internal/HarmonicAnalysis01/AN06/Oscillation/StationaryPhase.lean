import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.StationaryPhase
import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.StationaryCoordinate
import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.RapidNonstationary
import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.QuadraticPhase
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Complex Filter Function MeasureTheory Set
open scoped Asymptotics ContDiff Topology

namespace AN06.Oscillation

open private contDiff_of_contDiffAt_on_tsupport contDiff_phaseMul phaseFactor
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.RapidNonstationary

private theorem exists_stationary_cutoff {V : Set ℝ} {t₀ : ℝ}
    (hV : IsOpen V) (ht₀ : t₀ ∈ V) :
    ∃ χ : ℝ → ℂ, ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ V ∧ χ =ᶠ[𝓝 t₀] (fun _ => 1) := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds ht₀)
  let bump : ContDiffBump t₀ := ⟨R / 4, R / 2, by positivity, by linarith⟩
  let χ : ℝ → ℂ := fun t => (bump t : ℂ)
  have hsupport : support χ = support bump := by
    ext t
    simp [χ, Function.mem_support]
  have hχ : tsupport χ ⊆ V := by
    rw [tsupport, hsupport, ← tsupport, bump.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show bump.rOut < R from half_lt_self hR)).trans hball
  refine ⟨χ, Complex.ofRealCLM.contDiff.comp bump.contDiff, hχ, ?_⟩
  filter_upwards [bump.eventuallyEq_one] with t ht
  change bump t = 1 at ht
  simp [χ, ht]

private theorem nonstationary_error {U : Set ℝ} (hU : IsOpen U)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) {v : ℝ → ℂ}
    (hv : ContDiffOn ℝ ∞ v U) (hvc : HasCompactSupport v)
    (hvs : tsupport v ⊆ {t ∈ U | deriv φ t ≠ 0}) :
    (fun L : ℝ => ∫ t in U, phaseFactor φ L t * v t)
      =O[atTop] (fun L : ℝ => L ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := rapidNonstationaryOn hU hφ hv hvc hvs 2
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hdecay : (L ^ (2 : ℕ))⁻¹ ≤ L ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hset : (∫ t in U, phaseFactor φ L t * v t) = ∫ t, phaseFactor φ L t * v t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h => ht (hvs h).1)
  rw [hset, Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)]
  calc
    ‖∫ t, phaseFactor φ L t * v t‖ ≤ C * (L ^ (2 : ℕ))⁻¹ := by
      simpa only [phaseFactor, abs_of_pos hp, div_eq_mul_inv] using hbound L hp.ne'
    _ ≤ C * L ^ (-(3 / 2) : ℝ) := mul_le_mul_of_nonneg_left hdecay hC

private theorem leading_term_eq (L p D : ℝ) (a : ℂ) (hL : 0 < L) :
    Complex.exp ((↑(L * p) : ℂ) * I) *
      ((Real.sqrt (2 * Real.pi / L) : ℂ) *
        Complex.exp ((Real.pi : ℂ) * (Real.sign D : ℂ) / 4 * I) *
        (a / (Real.sqrt |D| : ℂ))) =
      Complex.exp ((↑(L * p + Real.pi * Real.sign D / 4) : ℂ) * I) *
        a * (Real.sqrt (2 * Real.pi / (L * |D|)) : ℂ) := by
  have hsqrt : Real.sqrt (2 * Real.pi / L) / Real.sqrt |D| =
      Real.sqrt (2 * Real.pi / (L * |D|)) := by
    rw [← div_div, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi / L)]
  have hphase : (↑(L * p + Real.pi * Real.sign D / 4) : ℂ) * I =
      (↑(L * p) : ℂ) * I + (Real.pi : ℂ) * (Real.sign D : ℂ) / 4 * I := by
    push_cast
    ring
  rw [hphase, Complex.exp_add, ← hsqrt, Complex.ofReal_div]
  ring

/-- Stationary phase with the full leading coefficient and an `O(L ^ (-3/2))`
error as the real frequency `L` tends to positive infinity. -/
theorem stationary_phase : Specs.AN06.Oscillation.stationaryPhaseType := by
  intro U φ u t₀ hU _ hφ hu huc hus ht₀ hcrit hunique hnondeg
  dsimp only
  let D := deriv (deriv φ) t₀
  let s := Real.sign D
  obtain ⟨a, b, c, d, y, z, htV, hVU, _, _, _, _, _, _, _, _, _, _, _, hchart⟩ :=
    stationaryCoordinate U φ t₀ hU (hus ht₀) hφ hcrit hnondeg
  obtain ⟨χ, hχ, hχs, hχ₀⟩ := exists_stationary_cutoff isOpen_Ioo htV
  have hu' : ContDiff ℝ ∞ u := contDiff_of_contDiffAt_on_tsupport fun t ht =>
    (hu t (hus ht)).contDiffAt (hU.mem_nhds (hus ht))
  let v : ℝ → ℂ := fun t => χ t * u t
  let r : ℝ → ℂ := fun t => (1 - χ t) * u t
  have hv : ContDiff ℝ ∞ v := hχ.mul hu'
  have hr : ContDiff ℝ ∞ r := (contDiff_const.sub hχ).mul hu'
  have hvs : tsupport v ⊆ Ioo a b := tsupport_mul_subset_left.trans hχs
  have hvc : HasCompactSupport v := huc.mono (support_mul_subset_right _ _)
  have hrc : HasCompactSupport r := huc.mono (support_mul_subset_right _ _)
  -- The complementary amplitude vanishes on a neighborhood of the critical point.
  have hrs : tsupport r ⊆ {t ∈ U | deriv φ t ≠ 0} := by
    intro t ht
    have htu : t ∈ tsupport u := tsupport_mul_subset_right ht
    refine ⟨hus htu, fun hzero => ?_⟩
    have ht_eq := hunique t htu hzero
    subst t
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
    filter_upwards [hχ₀] with x hx
    simp [r, hx]
  have hv₀ : v t₀ = u t₀ := by simp [v, hχ₀.eq_of_nhds]
  obtain ⟨w, hw, hwc, _, _, hw₀, hchange⟩ := hchart v hv hvc hvs
  have hquadratic := quadratic_phase w hw hwc s (Real.sign_apply_eq_of_ne_zero D hnondeg)
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hquadratic
  let leading : ℝ → ℂ := fun L =>
    Complex.exp ((↑(L * φ t₀ + Real.pi * s / 4) : ℂ) * I) *
      u t₀ * (Real.sqrt (2 * Real.pi / (L * |D|)) : ℂ)
  have hlocal : (fun L : ℝ => (∫ t in U, phaseFactor φ L t * v t) - leading L)
      =O[atTop] (fun L : ℝ => L ^ (-(3 / 2) : ℝ)) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [hC, eventually_gt_atTop (0 : ℝ)] with L hL hLpos
    have hquad (t : ℝ) : I * ((L * (s * t ^ 2 / 2) : ℝ) : ℂ) =
        (L : ℂ) * (s : ℂ) * (t : ℂ) ^ 2 / 2 * I := by
      push_cast
      ring
    have hchange' : (∫ t in U, phaseFactor φ L t * v t) =
        phaseFactor φ L t₀ * (∫ t : ℝ,
          Complex.exp ((L : ℂ) * (s : ℂ) * (t : ℂ) ^ 2 / 2 * I) * w t) := by
      have h := hchange L
      dsimp only [s, D] at hquad
      simp_rw [hquad] at h
      simpa only [mul_comm I, phaseFactor] using h
    have hleading : leading L =
        phaseFactor φ L t₀ * ((Real.sqrt (2 * Real.pi / L) : ℂ) *
          Complex.exp ((Real.pi : ℂ) * (s : ℂ) / 4 * I) * w 0) := by
      rw [hw₀, hv₀]
      exact (leading_term_eq L (φ t₀) D (u t₀) hLpos).symm
    rw [hchange', hleading, ← mul_sub, norm_mul,
      show ‖phaseFactor φ L t₀‖ = 1 from Complex.norm_exp_ofReal_mul_I _, one_mul]
    exact hL
  have hfar := nonstationary_error hU hφ hr.contDiffOn hrc hrs
  have hsplit (L : ℝ) : (∫ t in U, phaseFactor φ L t * u t) =
      (∫ t in U, phaseFactor φ L t * v t) + ∫ t in U, phaseFactor φ L t * r t := by
    have integrable_phase (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
        (hfs : tsupport f ⊆ U) : Integrable (fun t => phaseFactor φ L t * f t) :=
      (contDiff_phaseMul hU hφ hf hfs L).continuous.integrable_of_hasCompactSupport
        (hfc.mono (support_mul_subset_right _ _))
    rw [← integral_add (integrable_phase v hv hvc (hvs.trans hVU)).integrableOn
      (integrable_phase r hr hrc (fun _ ht => (hrs ht).1)).integrableOn]
    apply integral_congr_ae
    exact Eventually.of_forall fun t => by simp only [v, r]; ring
  change (fun L : ℝ => (∫ t in U, phaseFactor φ L t * u t) - leading L)
    =O[atTop] _
  simpa only [hsplit, add_sub_right_comm] using hlocal.add hfar

end AN06.Oscillation

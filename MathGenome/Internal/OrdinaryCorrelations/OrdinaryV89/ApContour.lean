import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApContour
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPrimitive
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Complex Filter Metric Set
open scoped Topology Interval NNReal ENNReal

namespace OrdinaryV89.ApContour

theorem cauchyIntegralFormula : ApContourSpec.cauchyIntegralFormula := by
  intro U f a z r _ hf _ hD hz
  have h := (hf.mono hD).circleIntegral_sub_inv_smul hz
  simp only [smul_eq_mul, inv_mul_eq_div] at h
  rw [h, ← mul_assoc, inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]

theorem taylorSeriesAndEstimate : ApContourSpec.taylorSeriesAndEstimate := by
  intro U f a r _ hf hr hD
  let R : ℝ≥0 := ⟨r, hr.le⟩
  let c : ℕ → ℂ := fun j ↦ iteratedDeriv j f a / j.factorial
  change (∀ z ∈ ball a r, HasSum (fun j ↦ c j * (z - a) ^ j) (f z)) ∧
    (∀ j, c j = (2 * (Real.pi : ℂ) * I)⁻¹ *
      (∮ w in C(a, r), f w / (w - a) ^ (j + 1))) ∧
    ∃ w₀ ∈ sphere a r, (∀ w ∈ sphere a r, ‖f w‖ ≤ ‖f w₀‖) ∧
      ∀ j, ‖c j‖ ≤ ‖f w₀‖ / r ^ j
  have hD' := hf.mono hD
  have hp : HasFPowerSeriesOnBall f (cauchyPowerSeries f a r) a (R : ℝ≥0∞) :=
    hD'.hasFPowerSeriesOnBall (R := R) hr
  have hp_eq : cauchyPowerSeries f a r = FormalMultilinearSeries.ofScalars ℂ c :=
    hp.hasFPowerSeriesAt.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hz' : z ∈ eball a (R : ℝ≥0∞) := by rwa [Metric.eball_coe]
    simpa only [hp_eq, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
      using hp.hasSum_sub hz'
  · intro j
    have h := hD'.circleIntegral_one_div_sub_center_pow_smul hr j
    simp only [smul_eq_mul, one_div, inv_mul_eq_div] at h
    rw [h]
    dsimp [c]
    rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc,
      inv_mul_cancel₀ two_pi_I_ne_zero, one_mul]
  · have hc : ContinuousOn (fun w ↦ ‖f w‖) (sphere a r) :=
      (hD'.continuousOn.mono sphere_subset_closedBall).norm
    obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_sphere a r).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr hr.le) hc
    refine ⟨w₀, hw₀, fun w hw ↦ hmax hw, fun j ↦ ?_⟩
    have havg : (2 * Real.pi)⁻¹ * (∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap a r θ)‖)
        ≤ ‖f w₀‖ := by
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := 2 * Real.pi) (f := fun θ ↦ ‖f (circleMap a r θ)‖)
        (C := ‖f w₀‖) (fun θ _ ↦ by simpa using hmax (circleMap_mem_sphere a hr.le θ))
      have hle : (∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap a r θ)‖) ≤
          (2 * Real.pi) * ‖f w₀‖ := by
        calc
          _ ≤ |∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap a r θ)‖| := le_abs_self _
          _ ≤ ‖f w₀‖ * (2 * Real.pi) := by
            simpa [Real.norm_eq_abs, abs_of_pos Real.two_pi_pos] using hint
          _ = _ := mul_comm _ _
      calc
        _ ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ‖f w₀‖) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
    calc
      ‖c j‖ = ‖cauchyPowerSeries f a r j‖ := by
        rw [hp_eq, FormalMultilinearSeries.ofScalars_norm]
      _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖f (circleMap a r θ)‖) *
          |r|⁻¹ ^ j := norm_cauchyPowerSeries_le f a r j
      _ ≤ ‖f w₀‖ * |r|⁻¹ ^ j := mul_le_mul_of_nonneg_right havg (by positivity)
      _ = _ := by rw [abs_of_pos hr, inv_pow, ← div_eq_mul_inv]

theorem zeroOrder : ApContourSpec.zeroOrder := by
  intro U f a hU hf ha
  have hfa := hf.analyticAt (hU.mem_nhds ha)
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [analyticOrderAt_eq_top]
    constructor
    · intro hzero
      have hmem : ∀ᶠ z in 𝓝 a, z ∈ U := hU.mem_nhds ha
      have h := hmem.and hzero
      obtain ⟨r, hr, hB⟩ := Metric.nhds_basis_ball.eventually_iff.mp h
      exact ⟨r, hr, fun z hz ↦ (hB hz).1, fun z hz ↦ (hB hz).2⟩
    · rintro ⟨r, hr, _, hzero⟩
      exact Filter.mem_of_superset (ball_mem_nhds a hr) hzero
  · have hcoeff (j : ℕ) : iteratedDeriv j f a / (j.factorial : ℂ) = 0 ↔
        iteratedDeriv j f a = 0 :=
      div_eq_zero_iff.trans (or_iff_left (Nat.cast_ne_zero.mpr j.factorial_ne_zero))
    simp only [ne_eq, hcoeff]
    have hfirst := analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hfa (n := n)
    have hfactor := hfa.analyticOrderAt_eq_natCast (n := n)
    constructor
    · intro h
      exact ⟨(hfirst.mp h).1, (hfirst.mp h).2, by simpa only [EventuallyEq, smul_eq_mul] using hfactor.mp h⟩
    · rintro ⟨hz, hn, _⟩
      exact hfirst.mpr ⟨hz, hn⟩

theorem identityPrinciple : ApContourSpec.identityPrinciple := by
  intro U f g a hU hconn hf hg ha heq
  exact (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd hU) hconn ha heq

theorem holomorphicLogOnDisk : ApContourSpec.holomorphicLogOnDisk := by
  intro f a b v r hf hne hb hv
  have hquot := (hf.deriv isOpen_ball).div hf hne
  obtain ⟨g, hgb, hg⟩ :=
    (ApPrimitive.primitiveOnBall isOpen_ball hquot (Subset.rfl)).with_val_at b v
  refine ⟨g, hgb, hg, ?_⟩
  have hconst (z : ℂ) (hz : z ∈ ball a r) :
      HasDerivAt (fun w ↦ exp (-(g w)) * f w) 0 z := by
    have hdf := (hf.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    convert ((hg z hz).neg.cexp.mul hdf) using 1
    simp only [Pi.neg_apply, Pi.div_apply]
    field_simp [hne z hz]
    ring
  have heq : EqOn (fun z ↦ exp (-(g z)) * f z) (fun _ ↦ 1) (ball a r) := by
    apply isOpen_ball.eqOn_of_deriv_eq (convex_ball a r).isPreconnected
      (fun z hz ↦ (hconst z hz).differentiableAt.differentiableWithinAt)
      (differentiableOn_const 1) (fun z hz ↦ by rw [(hconst z hz).deriv, deriv_const]) hb
    rw [hgb, ← hv, exp_neg, inv_mul_cancel₀ (exp_ne_zero v)]
  intro z hz
  have h := heq hz
  change exp (-(g z)) * f z = 1 at h
  rwa [exp_neg, inv_mul_eq_one₀ (exp_ne_zero _)] at h

end OrdinaryV89.ApContour

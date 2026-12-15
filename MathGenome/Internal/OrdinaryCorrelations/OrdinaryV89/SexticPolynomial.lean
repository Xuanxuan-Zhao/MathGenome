import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticPolynomial
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticLogBridge
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApContour
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Polynomial

namespace OrdinaryV89.SexticPolynomial

open Complex Metric Set PowerSeries Filter Real
open scoped Topology NNReal ENNReal ComplexConjugate
open SexticSeries

noncomputable section

private theorem norm_eval_le_coeffNorm (P : Polynomial ℂ) {r : ℝ}
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ‖P.eval z‖ ≤ coeffNorm r (P : PowerSeries ℂ) := by
  rw [coeffNorm_polynomial, P.eval_eq_sum, Polynomial.sum]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul, norm_pow]
  gcongr

private theorem continuous_coeffNorm (P : Polynomial ℂ) :
    Continuous (fun r ↦ coeffNorm r (P : PowerSeries ℂ)) := by
  simp only [coeffNorm_polynomial]
  fun_prop

private theorem hasFPowerSeriesAt_eval (P : Polynomial ℂ) :
    HasFPowerSeriesAt P.eval (FormalMultilinearSeries.ofScalars ℂ
      (fun n ↦ coeff n (P : PowerSeries ℂ))) 0 := by
  refine HasFPowerSeriesOnBall.hasFPowerSeriesAt (r := 1) ?_
  constructor
  · apply FormalMultilinearSeries.le_radius_of_bound (C := ∑ j ∈ P.support, ‖P.coeff j‖)
    intro n
    simp only [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one,
      one_pow, mul_one, Polynomial.coeff_coe]
    by_cases hn : n ∈ P.support
    · exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (P.coeff j)) hn
    · simp [Polynomial.notMem_support_iff.mp hn,
        Finset.sum_nonneg (fun j _ ↦ norm_nonneg (P.coeff j))]
  · simp
  · intro z _
    simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, Polynomial.coeff_coe]
    rw [P.eval_eq_sum, Polynomial.sum]
    exact hasSum_sum_of_ne_finset_zero (fun j hj ↦ by simp [Polynomial.notMem_support_iff.mp hj])

/-- Cauchy coefficient extraction with the unit-modulus Fourier weight on the boundary. -/
private theorem coeff_circleAverage {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall 0 r)) {a : ℕ → ℂ}
    (ha : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ a) 0) (m : ℕ) :
    circleAverage (fun z : ℂ ↦ ((r : ℂ) / z) ^ m * g z) 0 r = a m * (r : ℂ) ^ m := by
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hs := (hg.hasFPowerSeriesOnBall (R := R) hr).hasFPowerSeriesAt
  have he := hs.eq_formalMultilinearSeries ha
  have heval := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p m (fun _ ↦ (r : ℂ))) he
  rw [cauchyPowerSeries_apply, FormalMultilinearSeries.ofScalars_apply_eq] at heval
  rw [circleAverage_eq_circleIntegral hr.ne']
  simp only [sub_zero, smul_eq_mul] at heval ⊢
  rw [← heval]
  congr 1
  apply circleIntegral.integral_congr hr.le
  intro z _
  ring

/-- The positive Fourier coefficients of the real part are half the weighted Taylor
coefficients. Bound their norms by the mean when the real part is nonnegative. -/
private theorem norm_coeff_le_of_re_nonneg {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (closedBall 0 r)) {a : ℕ → ℂ}
    (ha : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ a) 0)
    (hpos : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ (g z).re) {m : ℕ} (hm : 0 < m) :
    r ^ m * ‖a m‖ ≤ 2 * (g 0).re := by
  let w : ℂ → ℂ := fun z ↦ ((r : ℂ) / z) ^ m
  -- On the circle, the weighted conjugate of `g` is the conjugate of `v`.
  let v : ℂ → ℂ := fun z ↦ (z / (r : ℂ)) ^ m * g z
  have hv : DifferentiableOn ℂ v (closedBall 0 r) := by
    dsimp [v]
    exact (((differentiable_id.div_const _).pow _).differentiableOn).mul hg
  have hgv := hg.continuousOn.mono sphere_subset_closedBall
  have hvint := (hv.continuousOn.mono sphere_subset_closedBall).circleIntegrable hr.le
  have hnonzero : ∀ z ∈ sphere (0 : ℂ) r, z ≠ 0 := by
    intro z hz
    exact norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hz]; exact hr.ne')
  have hwcont : ContinuousOn w (sphere (0 : ℂ) r) :=
    (continuousOn_const.div continuousOn_id hnonzero).pow _
  have hvmean : circleAverage v 0 r = 0 := by
    have hv' : DiffContOnCl ℂ v (ball 0 |r|) := by
      rw [abs_of_pos hr]
      exact (hv.mono closure_ball_subset_closedBall).diffContOnCl
    have h := hv'.circleAverage
    rw [h]
    simp [v, hm.ne']
  have hfmean : circleAverage (fun z ↦ (g z).re) 0 r = (g 0).re := by
    change circleAverage (reCLM ∘ g) 0 r = _
    rw [reCLM.circleAverage_comp_comm (hgv.circleIntegrable hr.le)]
    have hg' : DiffContOnCl ℂ g (ball 0 |r|) := by
      rw [abs_of_pos hr]
      exact (hg.mono closure_ball_subset_closedBall).diffContOnCl
    rw [hg'.circleAverage]
    rfl
  have hconj : ∀ z ∈ sphere (0 : ℂ) r, conj (v z) = w z * conj (g z) := by
    intro z hz
    have hzr := mem_sphere_zero_iff_norm.mp hz
    have hcr : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    have hcz : conj z * z = (r : ℂ) ^ 2 := by
      rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hzr, ofReal_pow]
    have hzdiv : conj z / (r : ℂ) = (r : ℂ) / z :=
      (div_eq_div_iff hcr (hnonzero z hz)).mpr (by simpa [pow_two] using hcz)
    simp only [v, w, map_mul, map_pow, map_div₀, conj_ofReal, hzdiv]
  have hwnorm : ∀ z ∈ sphere (0 : ℂ) r, ‖w z‖ = 1 := by
    intro z hz
    simp [w, norm_real, abs_of_pos hr, mem_sphere_zero_iff_norm.mp hz, hr.ne']
  have hsplit :
      (2 : ℂ) * circleAverage (fun z ↦ w z * ((g z).re : ℂ)) 0 r =
        circleAverage (fun z ↦ w z * g z) 0 r := by
    rw [← smul_eq_mul, ← circleAverage_fun_smul]
    calc
      _ = circleAverage (fun z ↦ w z * g z + conj (v z)) 0 r := by
        apply circleAverage_congr_sphere
        intro z hz
        rw [abs_of_pos hr] at hz
        simp only [smul_eq_mul, hconj z hz, ← mul_add, add_conj, ofReal_mul, ofReal_ofNat]
        ring
      _ = _ := by
        have hwint : CircleIntegrable (fun z ↦ w z * g z) 0 r :=
          (hwcont.mul hgv).circleIntegrable hr.le
        have hcint : CircleIntegrable (fun z ↦ conj (v z)) 0 r :=
          (continuous_conj.comp_continuousOn
            (hv.continuousOn.mono sphere_subset_closedBall)).circleIntegrable hr.le
        rw [circleAverage_fun_add hwint hcint]
        change _ + circleAverage ((conjCLE : ℂ →L[ℝ] ℂ) ∘ v) 0 r = _
        rw [ContinuousLinearMap.circleAverage_comp_comm _ hvint, hvmean, map_zero, add_zero]
  have hb : ‖circleAverage (fun z ↦ w z * ((g z).re : ℂ)) 0 r‖ ≤ (g 0).re :=
    norm_circleAverage_le_circleAverage_norm.trans (le_of_eq (by
      rw [← hfmean]
      apply circleAverage_congr_sphere
      intro z hz
      rw [abs_of_pos hr] at hz
      simp [hwnorm z hz, norm_real, abs_of_nonneg (hpos z hz)]))
  have he := congrArg norm hsplit
  rw [coeff_circleAverage hr hg ha m, norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr] at he
  norm_num at he
  linarith

theorem polynomialTest : SexticPolynomialSpec.polynomialTest := by
  intro r hr P Q hP _hQ hinv
  let E : Polynomial ℂ := 1 - P * Q
  change coeffNorm r (E : PowerSeries ℂ) < 1 at hinv
  -- The strict inverse error bound persists on a slightly larger disk.
  have hnear : ∀ᶠ s in 𝓝 r, coeffNorm s (E : PowerSeries ℂ) < 1 :=
    (continuous_coeffNorm E).continuousAt.eventually_lt continuousAt_const hinv
  obtain ⟨R, hrR, hR⟩ := hnear.exists_gt
  have hRpos := hr.trans hrR
  have hPne : ∀ z ∈ ball (0 : ℂ) R, P.eval z ≠ 0 := by
    intro z hz hz0
    have hn := (norm_eval_le_coeffNorm E (mem_ball_zero_iff.mp hz).le).trans_lt hR
    simp [E, hz0] at hn
  have hP0 : P.eval 0 = 1 := by
    simpa only [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero] using hP
  have hdiff : Differentiable ℂ P.eval :=
    fun z ↦ ((AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) P) z (mem_univ z)).differentiableAt
  obtain ⟨g, hg0, hgderiv, hexp⟩ :=
    ApContour.holomorphicLogOnDisk (b := 0) (v := 0)
      hdiff.differentiableOn hPne (mem_ball_self hRpos) (by simp [hP0])
  have hg : DifferentiableOn ℂ g (ball 0 R) :=
    fun z hz ↦ (hgderiv z hz).differentiableAt.differentiableWithinAt
  have hge : (fun z ↦ exp (g z)) =ᶠ[𝓝 0] P.eval :=
    Filter.mem_of_superset (ball_mem_nhds 0 hRpos) hexp
  let L := formalLog (P : PowerSeries ℂ) hP
  have hseries : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ
      (fun n ↦ coeff n L)) 0 :=
    SexticLogBridge.hasFPowerSeriesAt_formalLog _ hP _ _ (hasFPowerSeriesAt_eval P)
      (hg.analyticAt (ball_mem_nhds 0 hRpos)) hg0 hge
  have hL0 : constantCoeff L = 0 := constantCoeff_formalLog _ hP
  refine ⟨hL0, fun m hm ↦ ?_⟩
  let C := Real.log (coeffNorm r (P : PowerSeries ℂ))
  let G : ℂ → ℂ := fun z ↦ (C : ℂ) - g z
  have hG : DifferentiableOn ℂ G (closedBall 0 r) :=
    (hg.mono (closedBall_subset_ball hrR)).const_sub _
  have hGpos : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ (G z).re := by
    intro z hz
    have hzR := closedBall_subset_ball hrR (sphere_subset_closedBall hz)
    have hlog : Real.log ‖P.eval z‖ = (g z).re := by
      have he : exp (g z) = P.eval z := hexp hzR
      rw [← he, norm_exp, Real.log_exp]
    simpa [G, ← hlog, C] using Real.log_le_log
      (norm_pos_iff.mpr (hPne z hzR)) (norm_eval_le_coeffNorm P (mem_sphere_zero_iff_norm.mp hz).le)
  have hGs := (hasFPowerSeriesAt_const (c := (C : ℂ)) (e := (0 : ℂ))).sub hseries
  have hGseries : HasFPowerSeriesAt G
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (if n = 0 then (C : ℂ) else 0) - coeff n L)) 0 := by
    convert hGs using 1
    ext n
    by_cases hn : n = 0
    · subst n
      simp [FormalMultilinearSeries.ofScalars, constFormalMultilinearSeries]
    · simp [FormalMultilinearSeries.ofScalars, constFormalMultilinearSeries, hn]
  change r ^ m * ‖coeff m L‖ ≤ 2 * C
  simpa [G, hg0, Nat.ne_zero_of_lt hm] using
    norm_coeff_le_of_re_nonneg hr hG hGseries hGpos hm

end
end OrdinaryV89.SexticPolynomial

import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCoeff
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFlowData
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section

open Set Metric MeasureTheory Filter
open scoped Topology

namespace YeChenII

private abbrev smallDisk := ball (0 : ℂ) (1 / 2)
private abbrev unitInterval := Icc (0 : ℝ) 1

private lemma norm_mul_lt_half {u : ℂ} (hu : u ∈ smallDisk)
    {t : ℝ} (ht : t ∈ unitInterval) : ‖(t : ℂ) * u‖ < 1 / 2 := by
  rw [mem_ball_zero_iff] at hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hu

private lemma denominator_bound {u : ℂ} (hu : u ∈ smallDisk)
    {t : ℝ} (ht : t ∈ unitInterval) : (1 / 2 : ℝ) < ‖1 + (t : ℂ) * u‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (1 + (t : ℂ) * u)
  rw [norm_one, show (1 : ℂ) - (1 + (t : ℂ) * u) = -((t : ℂ) * u) by ring,
    norm_neg] at h
  linarith [norm_mul_lt_half hu ht]

private lemma denominator_ne {u : ℂ} (hu : u ∈ smallDisk)
    {t : ℝ} (ht : t ∈ unitInterval) : 1 + (t : ℂ) * u ≠ 0 :=
  norm_pos_iff.mp (lt_trans (by norm_num) (denominator_bound hu ht))

-- The three moments used by the coefficients share a uniform denominator bound.
private def momentKernel (m n : ℕ) (u : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ)^m / (1 + (t : ℂ) * u)^(n + 1)

private def moment (m n : ℕ) (u : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, momentKernel m n u t

private lemma kernel_continuous (m n : ℕ) {u : ℂ} (hu : u ∈ smallDisk) :
    ContinuousOn (momentKernel m n u) unitInterval := by
  unfold momentKernel
  exact ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun t ht => pow_ne_zero _ (denominator_ne hu ht))

private lemma kernel_integrable (m n : ℕ) {u : ℂ} (hu : u ∈ smallDisk) :
    IntervalIntegrable (momentKernel m n u) volume 0 1 :=
  (kernel_continuous m n hu).intervalIntegrable_of_Icc (by norm_num)

private lemma kernel_derivative (m n : ℕ) {u : ℂ} (hu : u ∈ smallDisk)
    {t : ℝ} (ht : t ∈ unitInterval) :
    HasDerivAt (fun w => momentKernel m n w t)
      (-((n + 1 : ℕ) : ℂ) * momentKernel (m + 1) (n + 1) u t) u := by
  have ha : HasDerivAt (fun w : ℂ => 1 + (t : ℂ) * w) (t : ℂ) u := by
    simpa using ((hasDerivAt_id u).const_mul (t : ℂ)).const_add 1
  have hd := denominator_ne hu ht
  convert (hasDerivAt_const u ((t : ℂ)^m)).div (ha.pow (n + 1))
    (pow_ne_zero _ hd) using 1
  · rfl
  · simp only [momentKernel, Pi.pow_apply, zero_mul, zero_sub, Nat.add_sub_cancel]
    rw [pow_succ' (t : ℂ) m, pow_succ' (1 + (t : ℂ) * u) (n + 1),
      pow_succ' (1 + (t : ℂ) * u) n, mul_pow]
    field_simp [hd]

private lemma kernel_norm_le (m n : ℕ) {u : ℂ} (hu : u ∈ smallDisk)
    {t : ℝ} (ht : t ∈ unitInterval) : ‖momentKernel m n u t‖ ≤ 2^(n + 1) := by
  rw [momentKernel, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  calc
    t^m / ‖1 + (t : ℂ) * u‖^(n + 1) ≤ 1 / ‖1 + (t : ℂ) * u‖^(n + 1) :=
      div_le_div_of_nonneg_right (pow_le_one₀ ht.1 ht.2) (by positivity)
    _ ≤ 1 / (1 / 2 : ℝ)^(n + 1) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by norm_num) (denominator_bound hu ht).le _)
    _ = _ := by rw [one_div, ← inv_pow]; norm_num

private lemma moment_analytic (m n : ℕ) : AnalyticOnNhd ℂ (moment m n) smallDisk := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  intro u hu
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hi {w : ℂ} (hw : w ∈ smallDisk) (j k : ℕ) :
      Integrable (momentKernel j k w) μ := (kernel_integrable j k hw).1
  have ht : ∀ᵐ t ∂μ, t ∈ unitInterval :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => Ioc_subset_Icc_self h)
  have hnhds : ∀ᶠ w in 𝓝 u, w ∈ smallDisk := isOpen_ball.mem_nhds hu
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun w t => momentKernel m n w t)
    (F' := fun w t => -((n + 1 : ℕ) : ℂ) * momentKernel (m + 1) (n + 1) w t)
    (bound := fun _ => (n + 1 : ℝ) * 2^(n + 2))
    (isOpen_ball.mem_nhds hu)
    (hnhds.mono fun w hw => (hi hw m n).aestronglyMeasurable)
    (hi hu m n)
    ((hi hu (m + 1) (n + 1)).const_mul _).aestronglyMeasurable
    (ht.mono fun t htu w hw => by
      rw [norm_mul, norm_neg, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (kernel_norm_le (m + 1) (n + 1) hw htu) (by positivity))
    (integrable_const _)
    (ht.mono fun t htu _ hw => kernel_derivative m n hw htu)).2
  have heq : moment m n = (fun w => ∫ t, momentKernel m n w t ∂μ) :=
    funext (fun w => intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1))
  exact heq ▸ hd.differentiableAt.differentiableWithinAt

private lemma denominator_slit {u : ℂ} (hu : u ∈ smallDisk)
    {t : ℝ} (ht : t ∈ unitInterval) : 1 + (t : ℂ) * u ∈ Complex.slitPlane := by
  have h := Complex.abs_re_le_norm ((t : ℂ) * u)
  have h' := neg_abs_le ((t : ℂ) * u).re
  exact Or.inl (by simp only [Complex.add_re, Complex.one_re]; linarith [norm_mul_lt_half hu ht])

-- Integrate the principal logarithm along the segment from 1 to 1 + u.
private lemma mul_moment_zero {u : ℂ} (hu : u ∈ smallDisk) :
    u * moment 0 0 u = Complex.log (1 + u) := by
  have hd (t : ℝ) (ht : t ∈ unitInterval) :
      HasDerivAt (fun s : ℝ => Complex.log (1 + (s : ℂ) * u))
        (u / (1 + (t : ℂ) * u)) t := by
    have h : HasDerivAt (fun w : ℂ => 1 + w * u) u (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const u).const_add 1
    exact (h.clog (denominator_slit hu ht)).comp_ofReal
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => Complex.log (1 + (s : ℂ) * u))
    (a := 0) (b := 1)
    (fun t ht => hd t (by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht))
    (by
      simpa [momentKernel, div_eq_mul_inv] using (kernel_integrable 0 0 hu).const_mul u)
  rw [moment, ← intervalIntegral.integral_const_mul]
  simpa [momentKernel, div_eq_mul_inv] using he

private lemma moment_zero_at_zero : moment 0 0 0 = 1 := by
  simp [moment, momentKernel]

private lemma phi_eq_inv_moment {u : ℂ} (hu : u ∈ smallDisk) :
    flowPhi u = (moment 0 0 u)⁻¹ := by
  change RtFlowDataSpec.flowPhi u = _
  by_cases h : u = 0
  · simp [h, RtFlowDataSpec.flowPhi, moment_zero_at_zero]
  · rw [RtFlowDataSpec.flowPhi, ite_eq_right h, ← mul_moment_zero hu, div_mul_eq_div_div,
      div_self h, one_div]

private lemma moment_zero_ne {u : ℂ} (hu : u ∈ smallDisk) : moment 0 0 u ≠ 0 := by
  intro h
  have hl : Complex.log (1 + u) = 0 := by rw [← mul_moment_zero hu, h, mul_zero]
  have he := Complex.exp_log (denominator_ne hu (t := 1) (by norm_num [unitInterval]))
  simp only [Complex.ofReal_one, one_mul, hl, Complex.exp_zero] at he
  have hu₀ : u = 0 := by linear_combination -he
  simp [hu₀, moment_zero_at_zero] at h

private lemma phi_analytic : AnalyticOnNhd ℂ flowPhi smallDisk := by
  intro u hu
  apply ((moment_analytic 0 0 u hu).inv (moment_zero_ne hu)).congr
  filter_upwards [isOpen_ball.mem_nhds hu] with w hw
  exact (phi_eq_inv_moment hw).symm

private def correctionIntegrand (u : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) * deriv flowPhi u / (1 + (t : ℂ) * u) -
    (t : ℂ)^2 * flowPhi u / (2 * (1 + (t : ℂ) * u)^2)

private lemma correctionIntegrand_eq (u : ℂ) :
    correctionIntegrand u =
      fun t => deriv flowPhi u * momentKernel 1 0 u t - (flowPhi u / 2) * momentKernel 2 1 u t := by
  funext t
  simp only [correctionIntegrand, momentKernel, pow_one,
    div_eq_mul_inv, mul_inv_rev]
  ring

private lemma correction_integrable {u : ℂ} (hu : u ∈ smallDisk) :
    IntervalIntegrable (correctionIntegrand u) volume 0 1 := by
  rw [correctionIntegrand_eq]
  exact ((kernel_integrable 1 0 hu).const_mul _).sub ((kernel_integrable 2 1 hu).const_mul _)

private lemma psi_eq_moments {u : ℂ} (hu : u ∈ smallDisk) :
    flowPsi u = -(deriv flowPhi u * moment 1 0 u - (flowPhi u / 2) * moment 2 1 u) := by
  change -(∫ t : ℝ in (0 : ℝ)..1, correctionIntegrand u t) = _
  rw [correctionIntegrand_eq, intervalIntegral.integral_sub
    ((kernel_integrable 1 0 hu).const_mul _) ((kernel_integrable 2 1 hu).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rfl

theorem flowCoefficientsAnalytic : RtCoeffSpec.flowCoefficientsAnalytic_type := by
  refine ⟨phi_analytic, ?_⟩
  intro u hu
  have hp := phi_analytic u hu
  apply (((hp.deriv.mul (moment_analytic 1 0 u hu)).sub
    ((hp.div analyticAt_const (by norm_num : (2 : ℂ) ≠ 0)).mul
      (moment_analytic 2 1 u hu))).neg).congr
  filter_upwards [isOpen_ball.mem_nhds hu] with w hw
  exact (psi_eq_moments hw).symm

theorem flowAffineStep : RtCoeffSpec.flowAffineStep_type := by
  intro u hu
  have h : (∫ t : ℝ in (0 : ℝ)..1, flowPhi u * momentKernel 0 0 u t) = 1 := by
    rw [intervalIntegral.integral_const_mul, ← moment, phi_eq_inv_moment hu,
      inv_mul_cancel₀ (moment_zero_ne hu)]
  simpa [momentKernel, div_eq_mul_inv] using h

theorem flowSecondDerivativeCancellation : RtCoeffSpec.flowSecondDerivativeCancellation_type := by
  intro u hu
  change (∫ t : ℝ in (0 : ℝ)..1, correctionIntegrand u t + flowPsi u) = 0
  rw [intervalIntegral.integral_add (correction_integrable hu) (intervalIntegrable_const),
    intervalIntegral.integral_const]
  change (∫ t : ℝ in (0 : ℝ)..1, correctionIntegrand u t) +
    ((1 : ℝ) - 0) • -(∫ t : ℝ in (0 : ℝ)..1, correctionIntegrand u t) = 0
  simp

theorem flowCorrectionExact : RtCoeffSpec.flowCorrectionExact_type := by
  obtain ⟨Ψ, hΨ⟩ := flowCoefficientsAnalytic.2.differentiableOn.isExactOn_ball
  refine ⟨Ψ, hΨ, ?_⟩
  intro U Δ hU hΔ hsmall
  have hderiv := (hΔ.analyticOnNhd hU).deriv.differentiableOn
  constructor
  · intro z hz
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact (hΨ _ (hsmall hz)).comp z ((hderiv.differentiableAt (hU.mem_nhds hz)).hasDerivAt)
  · intro hper z hz hshift
    have heq : (fun w : ℂ => Δ (w + 1)) =ᶠ[𝓝 z] Δ := by
      have hmem : ∀ᶠ w : ℂ in 𝓝 z, w + 1 ∈ U :=
        (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
          (hU.mem_nhds hshift)
      filter_upwards [hU.mem_nhds hz, hmem] with w hw hw'
      exact hper w hw hw'
    have hd := ((hΔ.differentiableAt (hU.mem_nhds hshift)).hasDerivAt.comp z
      ((hasDerivAt_id z).add_const 1))
    have hd' : HasDerivAt Δ (deriv Δ (z + 1)) z := by
      simpa using hd.congr_of_eventuallyEq heq.symm
    rw [hd'.deriv]

end YeChenII

import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LDisc
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LContinuation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticMoment
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticEulerLog
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter
open scoped Topology NNReal ENNReal

namespace OrdinaryV89.LDisc

open LDiscSpec
open Complex (I)

variable {q : ℕ} [NeZero q]

private theorem one_lt_discRadius : 1 < discRadius := by
  unfold discRadius
  exact Real.one_lt_exp_iff.mpr (by norm_num)

private theorem discRadius_lt_two : discRadius < 2 := by
  unfold discRadius
  exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_lt
    (by norm_num)

private theorem eventually_coefficient_bound (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (hprim : ψ.IsPrimitive) (hex : ¬ sexticExceptional ψ v) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ m ∧
      ‖sexticCoefficient ψ v m‖ ≤ Real.exp (-(5 / 10 ^ 7 : ℝ) * m) := by
  obtain ⟨m₀, hm₀, hB⟩ := SexticMoment.prime_power_coefficients
  have ht : Tendsto (fun m : ℕ ↦ Real.exp ((1 / 10 ^ 7 : ℝ) * m)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  filter_upwards [eventually_ge_atTop m₀, ht.eventually_ge_atTop (Real.log (sexticHeight ψ v))]
    with m hm hh
  exact ⟨hm₀.trans hm, hB m hm ψ v hprim hex hh⟩

private noncomputable def coefficients (ψ : DirichletCharacter ℂ q) (v : ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else sexticCoefficient ψ v n

private noncomputable def expansion (ψ : DirichletCharacter ℂ q) (v : ℝ) :
    FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (coefficients ψ v)

private noncomputable def radius : ℝ≥0 := ⟨discRadius, zero_le_one.trans one_lt_discRadius.le⟩

private theorem radius_le_expansion (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (hprim : ψ.IsPrimitive) (hex : ¬ sexticExceptional ψ v) :
    (radius : ℝ≥0∞) ≤ (expansion ψ v).radius := by
  apply FormalMultilinearSeries.le_radius_of_eventually_le _ 1
  filter_upwards [eventually_coefficient_bound ψ v hprim hex] with n hn
  simp only [radius, expansion, FormalMultilinearSeries.ofScalars_norm, coefficients,
    ite_eq_right (by omega : n ≠ 0)]
  calc
    _ ≤ Real.exp (-(5 / 10 ^ 7 : ℝ) * n) * discRadius ^ n :=
      mul_le_mul_of_nonneg_right hn.2 (pow_nonneg (Real.exp_pos _).le _)
    _ = 1 := by
      rw [discRadius, ← Real.exp_nat_mul, ← Real.exp_add]
      rw [show -(5 / 10 ^ 7 : ℝ) * n + n * (5 / 10 ^ 7 : ℝ) = 0 by ring, Real.exp_zero]

private theorem norm_lt_expansion_radius (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (hprim : ψ.IsPrimitive) (hex : ¬ sexticExceptional ψ v)
    {z : ℂ} (hz : ‖z‖ < discRadius) :
    (‖z‖₊ : ℝ≥0∞) < (expansion ψ v).radius := by
  refine lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr ?_) (radius_le_expansion ψ v hprim hex)
  exact hz

theorem absolute_convergence : absoluteConvergence := by
  intro q _ ψ v hprim hex z hz
  have hs := (expansion ψ v).summable_norm_mul_pow (norm_lt_expansion_radius ψ v hprim hex hz)
  have hs' : Summable (fun m : ℕ+ ↦ ‖expansion ψ v m‖ * ‖z‖ ^ (m : ℕ)) :=
    hs.comp_injective (i := fun m : ℕ+ ↦ (m : ℕ)) Subtype.val_injective
  simpa [expansion, coefficients, norm_mul, norm_pow, PNat.ne_zero] using hs'

private theorem expansion_sum_eq (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (hprim : ψ.IsPrimitive) (hex : ¬ sexticExceptional ψ v)
    {z : ℂ} (hz : ‖z‖ < discRadius) :
    (expansion ψ v).sum z = logarithmicSeries ψ v z := by
  have hs : Summable (fun n : ℕ ↦ coefficients ψ v n * z ^ n) := by
    apply Summable.of_norm
    simpa [expansion, norm_mul, norm_pow] using
      (expansion ψ v).summable_norm_mul_pow (norm_lt_expansion_radius ψ v hprim hex hz)
  change FormalMultilinearSeries.ofScalarsSum (coefficients ψ v) z = _
  simp only [FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul]
  rw [hs.tsum_eq_zero_add]
  simp only [coefficients, ite_true, zero_mul, zero_add, Nat.add_one_ne_zero,
    ite_false]
  exact (tsum_pnat_eq_tsum_succ (f := fun n ↦ sexticCoefficient ψ v n * z ^ n)).symm

private theorem analytic_logarithmicSeries (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (hprim : ψ.IsPrimitive) (hex : ¬ sexticExceptional ψ v) :
    AnalyticOnNhd ℂ (logarithmicSeries ψ v) (Metric.ball 0 discRadius) := by
  apply (analyticOnNhd_congr Metric.isOpen_ball (fun z hz ↦
    expansion_sum_eq ψ v hprim hex (by simpa using hz))).mp
  intro z hz
  have h := norm_lt_expansion_radius ψ v hprim hex (by simpa using hz : ‖z‖ < discRadius)
  exact ((expansion ψ v).hasFPowerSeriesOnBall (zero_le.trans_lt h)).analyticAt_of_mem
    (by simpa [mem_eball_zero_iff, enorm_eq_nnnorm] using h)

private theorem pole_avoided (ψ : DirichletCharacter ℂ q) (v : ℝ)
    (hprim : ψ.IsPrimitive) (hex : ¬ sexticExceptional ψ v)
    {z : ℂ} (hz : ‖z‖ < discRadius) :
    2 - (v : ℂ) * I - z ≠ 1 ∨ ψ ≠ 1 := by
  by_cases hχ : ψ = 1
  · left
    have hq : 1 = q := by rwa [DirichletCharacter.IsPrimitive, hχ,
      DirichletCharacter.conductor_one] at hprim
    have hv : 2 < |v| := by
      apply lt_of_not_ge
      intro hv
      apply hex
      refine ⟨?_, hv⟩
      subst q
      subst ψ
      simp [sexticExceptionalCharacters]
    intro hp
    have him := congrArg Complex.im hp
    simp [Complex.mul_im] at him
    have him' : z.im = -v := by linarith
    have hz' : |v| ≤ ‖z‖ := by simpa [him'] using Complex.abs_im_le_norm z
    exact (not_lt_of_ge (hz'.trans_lt (hz.trans discRadius_lt_two)).le) hv
  · exact Or.inr hχ

theorem log_identity : logIdentity := by
  intro q _ ψ v hprim hex z hz
  let c : ℂ := 2 - (v : ℂ) * I
  have hleft : AnalyticOnNhd ℂ (fun w : ℂ ↦ ψ.LFunction (c - w))
      (Metric.ball 0 discRadius) := by
    intro w hw
    exact (LContinuation.holomorphy ψ (c - w)
      (pole_avoided ψ v hprim hex (by simpa using hw))).comp
      (analyticAt_const.sub analyticAt_id)
  have hright : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ ψ.LFunction c * Complex.exp (logarithmicSeries ψ v w))
      (Metric.ball 0 discRadius) := by
    intro w hw
    exact analyticAt_const.mul (analytic_logarithmicSeries ψ v hprim hex w hw).cexp'
  have hsmall : (fun w : ℂ ↦ ψ.LFunction (c - w)) =ᶠ[𝓝 0]
      (fun w : ℂ ↦ ψ.LFunction c * Complex.exp (logarithmicSeries ψ v w)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 by norm_num)]
      with w hw
    obtain ⟨_, _, heq, hlog⟩ := SexticEulerLog.diskIdentity ψ v w (by simpa using hw)
    rw [← heq, hlog, (SexticEulerLog.diskIdentity ψ v 0 (by simp)).2.2.1]
    simp [c, logarithmicSeries]
  exact hleft.eqOn_of_preconnected_of_eventuallyEq hright
    (convex_ball (0 : ℂ) discRadius).isPreconnected
    (Metric.mem_ball_self (zero_lt_one.trans one_lt_discRadius)) hsmall (by simpa using hz)

private theorem half_plane_nonvanishing (ψ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) : ψ.LFunction s ≠ 0 := by
  rw [ψ.LFunction_eq_LSeries hs]
  exact DirichletCharacter.LSeries_ne_zero_of_one_lt_re ψ hs

theorem disc_nonvanishing : discNonvanishing := by
  intro q _ ψ v hprim hex z hz
  rw [log_identity ψ v hprim hex z hz]
  exact mul_ne_zero (half_plane_nonvanishing ψ (by simp [Complex.mul_re]))
    (Complex.exp_ne_zero _)

theorem line_nonvanishing : lineNonvanishing := by
  intro q _ ψ v hprim hex s hv hs
  by_cases h : 1 < s.re
  · exact half_plane_nonvanishing ψ h
  let z : ℂ := ((2 - s.re : ℝ) : ℂ)
  have hz : ‖z‖ < discRadius := by
    rw [show ‖z‖ = 2 - s.re from Complex.norm_of_nonneg (by linarith)]
    linarith
  have heq : 2 - (v : ℂ) * I - z = s := by
    apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im, hv]
  rw [← heq]
  exact disc_nonvanishing ψ v hprim hex z hz

end OrdinaryV89.LDisc

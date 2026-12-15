import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApHilbert
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

open Complex Filter Metric Set
open scoped Topology NNReal ENNReal Interval

namespace OrdinaryV89.ApHilbert

theorem boundedLinearImages : ApHilbertSpec.boundedLinearImages := by
  intro E K _ _ _ _ _ _ L
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f a r hf
    simp only [circleIntegral, ← map_smul]
    exact (L.intervalIntegral_comp_comm hf.out).symm
  · intro ι b c v hv
    exact ⟨by simpa only [map_smul] using L.hasSum hv, fun j ↦ L.le_opNorm (c j)⟩
  · intro f U hf
    exact L.differentiable.comp_differentiableOn hf
  · intro f a m hf
    simpa only [Function.comp_def, map_smul] using (L.analyticAt _).comp hf


theorem circleRiemannSums : ApHilbertSpec.circleRiemannSums := by
  intro E _ _ _ f a r hr hf ε hε
  let g : ℝ → E := fun t ↦ deriv (circleMap a r) t • f (circleMap a r t)
  have hg : Continuous g := by
    apply Continuous.smul
    · rw [show deriv (circleMap a r) = fun θ ↦ circleMap 0 r θ * I from
        funext (deriv_circleMap a r)]
      fun_prop
    · exact hf.comp_continuous (continuous_circleMap a r) (circleMap_mem_sphere a hr)
  let C := ε / (2 * (2 * Real.pi))
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hg.continuousOn (s := Icc 0 (2 * Real.pi))))
      C hC
  refine ⟨δ, hδ, fun n t τ ht hlo hhi hpart ↦ ?_⟩
  have hinter (j : ℕ) (hj : j < n) :
      ‖(t (j + 1) - t j) • g (τ j) - (∫ x in t j..t (j + 1), g x)‖ ≤
        C * (t (j + 1) - t j) := by
    have hjle := ht (Nat.le_succ j)
    have hsub : Icc (t j) (t (j + 1)) ⊆ Icc 0 (2 * Real.pi) := by
      apply Icc_subset_Icc
      · simpa [hlo] using ht (Nat.zero_le j)
      · simpa [hhi] using ht (Nat.succ_le_of_lt hj)
    rw [← intervalIntegral.integral_const, ← intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hjle)])
    intro x hx
    have hx' : x ∈ Icc (t j) (t (j + 1)) := by
      rw [uIoc_of_le hjle] at hx
      exact ⟨hx.1.le, hx.2⟩
    rw [← dist_eq_norm]
    apply (hd _ (hsub (hpart j hj).1) _ (hsub hx') ?_).le
    rw [Real.dist_eq, abs_lt]
    have hτ := (hpart j hj).1
    have hm := (hpart j hj).2
    constructor <;> linarith [hτ.1, hτ.2, hx'.1, hx'.2]
  change ‖(∑ j ∈ Finset.range n, (t (j + 1) - t j) • g (τ j)) -
    (∫ x in 0..2 * Real.pi, g x)‖ < ε
  rw [← hlo, ← hhi, ← intervalIntegral.sum_integral_adjacent_intervals
    (fun j _ ↦ hg.intervalIntegrable (t j) (t (j + 1))), ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        ‖(t (j + 1) - t j) • g (τ j) - (∫ x in t j..t (j + 1), g x)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range n, C * (t (j + 1) - t j) :=
      Finset.sum_le_sum fun j hj ↦ hinter j (Finset.mem_range.mp hj)
    _ = ε / 2 := by
      rw [← Finset.mul_sum, Finset.sum_range_sub t n, hlo, hhi, sub_zero]
      dsimp [C]
      field_simp
    _ < ε := by linarith

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem diskFormula {F : ℂ → H} {U : Set ℂ} {a z : ℂ} {r : ℝ}
    (_hU : IsOpen U) (hF : ContinuousOn F U) (hw : ApHilbertSpec.WeakHolomorphic F U)
    (hD : closedBall a r ⊆ U) (hz : z ∈ ball a r) :
    F z = (2 * (Real.pi : ℂ) * I)⁻¹ • ∮ w in C(a, r), (w - z)⁻¹ • F w := by
  let v := F z - (2 * (Real.pi : ℂ) * I)⁻¹ • ∮ w in C(a, r), (w - z)⁻¹ • F w
  have hr := nonempty_ball.mp ⟨z, hz⟩
  have hker : CircleIntegrable (fun w ↦ (w - z)⁻¹ • F w) a r := by
    apply ContinuousOn.circleIntegrable hr.le
    refine ((continuous_id.sub continuous_const).continuousOn.inv₀ ?_).smul
      (hF.mono (sphere_subset_closedBall.trans hD))
    intro w hw'
    exact sub_ne_zero.mpr (fun e ↦ (mem_ball.mp hz).ne (mem_sphere.mp ((show w = z from e) ▸ hw')))
  have htest (h : H) : innerSL ℂ h v = 0 := by
    have hh := ((hw h).mono (closure_ball_subset_closedBall.trans hD)).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz
    change (2 * (Real.pi : ℂ) * I)⁻¹ •
      (∮ w in C(a, r), (w - z)⁻¹ • innerSL ℂ h (F w)) = innerSL ℂ h (F z) at hh
    dsimp only [v]
    rw [map_sub, map_smul, (boundedLinearImages H ℂ (innerSL ℂ h)).1 hker]
    simp only [map_smul, hh, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (htest v))

theorem vectorTaylor : ApHilbertSpec.vectorTaylor := by
  intro H _ _ _ F U hU hF hw
  have hdisk (a : ℂ) (r : ℝ≥0) (hr : 0 < r) (hD : closedBall a r ⊆ U) :
      HasFPowerSeriesOnBall F (cauchyPowerSeries F a r) a r := by
    have hci := (hF.mono (sphere_subset_closedBall.trans hD)).circleIntegrable r.2
    refine (hasFPowerSeriesOn_cauchy_integral hci hr).congr ?_
    intro z hz
    exact (diskFormula hU hF hw hD (by rwa [← Metric.eball_coe])).symm
  refine ⟨?_, fun a r hr hD ↦
    ⟨fun _ hz ↦ diskFormula hU hF hw hD hz, hdisk a r hr hD, ?_, ?_⟩⟩
  · intro a ha
    obtain ⟨r, hr, hD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ha)
    exact (hdisk a ⟨r, hr.le⟩ hr hD).analyticAt.differentiableAt.differentiableWithinAt
  · intro z hz
    have hz' : z ∈ eball a (r : ℝ≥0∞) := by rwa [Metric.eball_coe]
    simpa [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply, smul_smul, ← mul_assoc]
      using (hdisk a r hr hD).hasSum_sub hz'
  · have hc := (hF.mono (sphere_subset_closedBall.trans hD)).norm
    obtain ⟨w₀, hw₀, hmax⟩ := (isCompact_sphere a (r : ℝ)).exists_isMaxOn
      (NormedSpace.sphere_nonempty.mpr r.2) hc
    refine ⟨w₀, hw₀, fun w hw ↦ hmax hw, fun j ↦ ?_⟩
    have hr' : 0 < (r : ℝ) := hr
    have hb := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      (f := fun w ↦ (w - a)⁻¹ ^ j • (w - a)⁻¹ • F w)
      r.2 (C := ((r : ℝ) ^ j * r)⁻¹ * ‖F w₀‖) (fun w hw ↦ by
        have hn : ‖w - a‖ = r := by simpa [mem_sphere, dist_eq_norm] using hw
        simp only [norm_smul, norm_pow, norm_inv, hn, mul_inv_rev, inv_pow]
        calc
          _ = ((r : ℝ) ^ j)⁻¹ * (r : ℝ)⁻¹ * ‖F w‖ := by ring
          _ ≤ _ := by rw [mul_comm (r : ℝ)⁻¹]; gcongr; exact hmax hw)
    calc
      _ ≤ (r : ℝ) * ((((r : ℝ) ^ j * r)⁻¹) * ‖F w₀‖) := by
        simpa [cauchyPowerSeries, ContinuousMultilinearMap.mkPiRing_apply] using hb
      _ = _ := by field_simp

theorem vectorLaurent : ApHilbertSpec.vectorLaurent := by
  intro H _ _ _ F G U a m hU ha hG hw heq r hr hD
  obtain ⟨_, _, hsum, hnorm⟩ := (vectorTaylor H hU hG hw).2 a r hr hD
  refine ⟨fun j ↦ cauchyPowerSeries G a r j (fun _ ↦ 1), ?_, hnorm⟩
  intro z hz hza
  have he := heq (show z ∈ U \ {a} from ⟨hD (ball_subset_closedBall hz), hza⟩)
  have hp' := (hsum z hz).const_smul (((z - a) ^ m)⁻¹)
  rw [he, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hza)), one_smul] at hp'
  convert hp' using 1
  funext j
  rw [zpow_sub₀ (sub_ne_zero.mpr hza)]
  simp only [div_eq_mul_inv, zpow_natCast, smul_smul, mul_comm]

end Hilbert

section Strip

open ApHilbertSpec MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

omit [CompactSpace X] in
private theorem heightPower_apply (y : C(X, ℝ)) (hy : ∀ x, 0 < y x) (s : ℂ) (x : X) :
    heightPower y hy s x = (y x : ℂ)^s := by
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (hy x).ne'), ← ofReal_log (hy x).le]
  rfl

private theorem heightPower_analytic (y : C(X, ℝ)) (hy : ∀ x, 0 < y x) (s₀ : ℂ) :
    AnalyticAt ℂ (heightPower y hy) s₀ := by
  let logY : C(X, ℂ) := ⟨fun x ↦ Real.log (y x),
    Complex.continuous_ofReal.comp (y.continuous.log (fun x ↦ (hy x).ne'))⟩
  have heq : heightPower y hy = fun s ↦ NormedSpace.exp (s • logY) := by
    funext s
    ext x
    rw [NormedSpace.exp_continuousMap_eq]
    change Complex.exp ((Real.log (y x) : ℂ) * s) =
      NormedSpace.exp (s * (Real.log (y x) : ℂ))
    rw [← Complex.exp_eq_exp_ℂ, mul_comm]
  rw [heq]
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp (analyticAt_id.fun_smul analyticAt_const)

theorem analyticHeightStrip : ApHilbertSpec.analyticHeightStrip := by
  intro X _ _ y hy w
  have hw (s₀ : ℂ) : AnalyticAt ℂ (fun s ↦ w * heightPower y hy s) s₀ :=
    analyticAt_const.mul (heightPower_analytic y hy s₀)
  exact ⟨heightPower_apply y hy, hw, fun {_ s₀} hA ↦ hA.smul (hw s₀).meromorphicAt⟩

private theorem power_hasDerivAt (s : ℂ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ ↦ (v : ℂ)^s) (s * (u : ℂ)^(s - 1)) u := by
  by_cases hs : s = 0
  · simpa [hs] using (hasDerivAt_const u (1 : ℂ))
  · exact hasDerivAt_ofReal_cpow_const hu.ne' hs

private theorem cutoff_hasDerivAt (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ) (s : ℂ)
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ ↦ χ v * (v : ℂ)^s)
      (deriv χ u * (u : ℂ)^s + s * (χ u * (u : ℂ)^(s - 1))) u := by
  convert (((hχ.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)) u).hasDerivAt.mul
    (power_hasDerivAt s hu)) using 1
  ring

private theorem cutoff_deriv_hasDerivAt (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ) (s : ℂ)
    {u : ℝ} (hu : 0 < u) :
    HasDerivAt (deriv (fun v : ℝ ↦ χ v * (v : ℂ)^s))
      (deriv (deriv χ) u * (u : ℂ)^s + (2 * s) * (deriv χ u * (u : ℂ)^(s - 1)) +
        (s * (s - 1)) * (χ u * (u : ℂ)^(s - 2))) u := by
  have h := ((hχ.differentiable_deriv_two u).hasDerivAt.mul (power_hasDerivAt s hu)).add
    ((cutoff_hasDerivAt χ hχ (s - 1) hu).const_mul s)
  rw [show s - 1 - 1 = s - 2 by ring] at h
  have heq : (fun v : ℝ ↦ deriv χ v * (v : ℂ)^s + s * (χ v * (v : ℂ)^(s - 1))) =ᶠ[𝓝 u]
      deriv (fun v : ℝ ↦ χ v * (v : ℂ)^s) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact (cutoff_hasDerivAt χ hχ s hv).deriv.symm
  convert h.congr_of_eventuallyEq heq.symm using 1
  ring

theorem cutoffJetValues : ApHilbertSpec.cutoffJetValues := by
  intro X _ _ y hy χ hχ A B s x
  let v := cutoffMean χ A B s
  have hfirst {u : ℝ} (hu : 0 < u) :=
    ((cutoff_hasDerivAt χ hχ s hu).const_mul (A s)).add
      ((cutoff_hasDerivAt χ hχ (2 - s) hu).const_mul (B s))
  have hsecond := ((cutoff_deriv_hasDerivAt χ hχ s (hy x)).const_mul (A s)).add
    ((cutoff_deriv_hasDerivAt χ hχ (2 - s) (hy x)).const_mul (B s))
  have heq : (fun u : ℝ ↦ A s * deriv (fun w : ℝ ↦ χ w * (w : ℂ)^s) u +
    B s * deriv (fun w : ℝ ↦ χ w * (w : ℂ)^(2 - s)) u) =ᶠ[𝓝 (y x)] deriv v := by
    filter_upwards [Ioi_mem_nhds (hy x)] with u hu
    rw [(cutoff_hasDerivAt χ hχ s hu).deriv, (cutoff_hasDerivAt χ hχ (2 - s) hu).deriv]
    exact (hfirst hu).deriv.symm
  have h₀ : meanJet y hy χ hχ A B s 0 x = v (y x) := by
    simp [meanJet, cutoffJet, v, cutoffMean, heightPower_apply, smul_eq_mul]
  have h₁ : meanJet y hy χ hχ A B s 1 x = deriv v (y x) := by
    have h := (hfirst (hy x)).deriv
    change deriv v (y x) = _ at h
    rw [h]
    simp [meanJet, cutoffJet, heightPower_apply, smul_eq_mul]
    ring
  have h₂ : meanJet y hy χ hχ A B s 2 x = deriv (deriv v) (y x) := by
    rw [(hsecond.congr_of_eventuallyEq heq.symm).deriv]
    simp [meanJet, cutoffJet, heightPower_apply, smul_eq_mul]
    ring
  refine ⟨h₀, h₁, h₂, ?_⟩
  change forcing y hy χ hχ A B s x = -(heightLaplacian v (y x) - s * (2 - s) * v (y x))
  simp only [forcing, ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
    ContinuousMap.pow_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk,
    h₀, h₁, h₂, heightLaplacian, smul_eq_mul]
  ring


private theorem uncutMean_eigen (A B : ℂ → ℂ) (s : ℂ) {u : ℝ} (hu : 0 < u) :
    heightLaplacian (cutoffMean 1 A B s) u = s * (2 - s) * cutoffMean 1 A B s u := by
  have hf {v : ℝ} (hv : 0 < v) :=
    ((power_hasDerivAt s hv).const_mul (A s)).add
      ((power_hasDerivAt (2 - s) hv).const_mul (B s))
  have hv' : cutoffMean 1 A B s =
      (fun v : ℝ ↦ A s * (v : ℂ)^s) + (fun v : ℝ ↦ B s * (v : ℂ)^(2 - s)) := by
    funext v
    simp [cutoffMean]
  have hfirst : deriv (cutoffMean 1 A B s) u =
      A s * (s * (u : ℂ)^(s - 1)) + B s * ((2 - s) * (u : ℂ)^((2 - s) - 1)) := by
    rw [hv']
    exact (hf hu).deriv
  have hh := (((power_hasDerivAt (s - 1) hu).const_mul s).const_mul (A s)).add
    (((power_hasDerivAt ((2 - s) - 1) hu).const_mul (2 - s)).const_mul (B s))
  have heq : (fun v : ℝ ↦ A s * (s * (v : ℂ)^(s - 1)) +
    B s * ((2 - s) * (v : ℂ)^((2 - s) - 1))) =ᶠ[𝓝 u] deriv (cutoffMean 1 A B s) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    rw [show cutoffMean 1 A B s = _ from hv']
    exact (hf hv).deriv.symm
  have hsecond := (hh.congr_of_eventuallyEq heq.symm).deriv
  rw [show s - 1 - 1 = s - 2 by ring, show 2 - s - 1 - 1 = 2 - s - 2 by ring] at hsecond
  unfold heightLaplacian
  rw [hfirst, hsecond]
  have hn : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu.ne'
  simp only [cutoffMean, Pi.one_apply, one_mul]
  rw [cpow_sub s 1 hn, cpow_sub (2 - s) 1 hn, cpow_sub s 2 hn, cpow_sub (2 - s) 2 hn,
    Complex.cpow_one, Complex.cpow_two]
  field_simp
  ring

theorem forcingSupport : ApHilbertSpec.forcingSupport := by
  intro T χ A B _ hzero hone s u hu hout
  by_cases hlow : u < T
  · have heq : cutoffMean χ A B s =ᶠ[𝓝 u] (0 : ℝ → ℂ) := by
      filter_upwards [Iio_mem_nhds hlow] with v hv
      simp [cutoffMean, hzero hv]
    rw [heightLaplacian, heq.eq_of_nhds, heq.deriv_eq, heq.deriv.deriv_eq]
    simp
  · have hhigh : 2 * T < u := lt_of_not_ge (fun h ↦ hout ⟨le_of_not_gt hlow, h⟩)
    have heq : cutoffMean χ A B s =ᶠ[𝓝 u] cutoffMean 1 A B s := by
      filter_upwards [Ioi_mem_nhds hhigh] with v hv
      simp [cutoffMean, hone hv]
    rw [heightLaplacian, heq.eq_of_nhds, heq.deriv_eq, heq.deriv.deriv_eq]
    exact uncutMean_eigen A B s hu

private theorem cutoffJet_analytic (y : C(X, ℝ)) (hy : ∀ x, 0 < y x)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ) (s₀ : ℂ) :
    AnalyticAt ℂ (cutoffJet y hy χ hχ) s₀ := by
  apply analyticAt_pi_iff.mpr
  intro j
  have h (s : ℂ) := heightPower_analytic y hy s
  have h₁ : AnalyticAt ℂ (fun s ↦ heightPower y hy (s - 1)) s₀ :=
    (h (s₀ - 1)).comp (f := fun s : ℂ ↦ s - 1) (analyticAt_id.sub analyticAt_const : AnalyticAt ℂ (fun s : ℂ ↦ s - 1) s₀)
  have h₂ : AnalyticAt ℂ (fun s ↦ heightPower y hy (s - 2)) s₀ :=
    (h (s₀ - 2)).comp (f := fun s : ℂ ↦ s - 2) (analyticAt_id.sub analyticAt_const : AnalyticAt ℂ (fun s : ℂ ↦ s - 2) s₀)
  fin_cases j
  · exact analyticAt_const.mul (h s₀)
  · exact (analyticAt_const.mul (h s₀)).add
      (analyticAt_id.fun_smul (analyticAt_const.mul h₁))
  · exact ((analyticAt_const.mul (h s₀)).add
      ((analyticAt_const.mul analyticAt_id).fun_smul (analyticAt_const.mul h₁))).add
      ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).fun_smul
        (analyticAt_const.mul h₂))

private theorem forcing_analytic_cleared (y : C(X, ℝ)) (hy : ∀ x, 0 < y x)
    (χ : ℝ → ℂ) (hχ : ContDiff ℝ 2 χ) (A B : ℂ → ℂ) (s₀ : ℂ) (m : ℕ)
    (hJ : AnalyticAt ℂ (fun s ↦ (s - s₀)^m • meanJet y hy χ hχ A B s) s₀) :
    AnalyticAt ℂ (fun s ↦ (s - s₀)^m • forcing y hy χ hχ A B s) s₀ := by
  let Y : C(X, ℂ) := ⟨fun x ↦ y x, Complex.continuous_ofReal.comp y.continuous⟩
  have hJ' := analyticAt_pi_iff.mp hJ
  have hform : (fun s ↦ (s - s₀)^m • forcing y hy χ hχ A B s) = fun s ↦
      Y^2 * ((s - s₀)^m • meanJet y hy χ hχ A B s 2) -
      Y * ((s - s₀)^m • meanJet y hy χ hχ A B s 1) +
      (s * (2 - s)) • ((s - s₀)^m • meanJet y hy χ hχ A B s 0) := by
    funext s
    simp only [forcing, Y, smul_add, smul_sub, mul_smul_comm, smul_comm (s * (2 - s))]
  rw [hform]
  exact ((analyticAt_const.mul (hJ' 2)).sub (analyticAt_const.mul (hJ' 1))).add
    ((analyticAt_id.mul (analyticAt_const.sub analyticAt_id)).fun_smul (hJ' 0))

theorem meromorphicForcing : ApHilbertSpec.meromorphicForcing := by
  intro X _ _ _ _ μ _ y hy χ hχ A B s₀ hA hB
  have h₁ := cutoffJet_analytic y hy χ hχ s₀
  have h₂ := (cutoffJet_analytic y hy χ hχ (2 - s₀)).comp
    (analyticAt_const.sub analyticAt_id)
  have hJ : MeromorphicAt (meanJet y hy χ hχ A B) s₀ :=
    (hA.smul h₁.meromorphicAt).add (hB.smul h₂.meromorphicAt)
  obtain ⟨m, hm⟩ := hJ
  refine ⟨m, hm, ?_, ?_⟩
  · simpa only [Function.comp_def, map_smul] using ((ContinuousMap.toLp 2 μ ℂ).analyticAt _).comp
      (forcing_analytic_cleared y hy χ hχ A B s₀ m hm)
  · obtain ⟨p, r, hp⟩ := hm
    exact ⟨p, r, hp, fun _ hρ ↦ hp.tendstoUniformlyOn' hρ⟩

end Strip
end OrdinaryV89.ApHilbert

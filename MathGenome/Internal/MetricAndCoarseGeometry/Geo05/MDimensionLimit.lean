import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MDistortion
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MDimensionLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

set_option autoImplicit false

open Filter
open scoped ENNReal Topology

namespace Geo05.MDimensionLimit

open MDistortion

/-- Each fixed nonnegative radius eventually lies below the distance cutoff
as the dimension tends to infinity. -/
theorem eventually_below_cutoff (K r : ℝ) (hr : 0 ≤ r) :
    ∀ᶠ N : ℝ in atTop, ENNReal.ofReal r < D K N := by
  by_cases hK : 0 < K
  · filter_upwards [eventually_gt_atTop (1 : ℝ),
      eventually_gt_atTop (1 + (r / Real.pi) ^ 2 * K)] with N hN hlarge
    have hsquare : (r / Real.pi) ^ 2 < (N - 1) / K :=
      (lt_div_iff₀ hK).2 (by linarith)
    have hlt : r < Real.pi * Real.sqrt ((N - 1) / K) := by
      rw [mul_comm Real.pi]
      exact (div_lt_iff₀ Real.pi_pos).1 (Real.lt_sqrt_of_sq_lt hsquare)
    rw [D_eq K N hN, ite_eq_left hK, ENNReal.ofReal_lt_ofReal_iff (hr.trans_lt hlt)]
    exact hlt
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
    rw [D_eq K N hN, ite_eq_right hK]
    exact ENNReal.ofReal_lt_top

private theorem tendsto_dimension_sub_one :
    Tendsto (fun N : ℝ => N - 1) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  filter_upwards [eventually_ge_atTop (a + 1)] with N hN
  exact le_sub_iff_add_le.2 hN

private theorem tendsto_scaled_radial {F scale : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hF : Tendsto (fun x => F x / x) (𝓝[≠] 0) (𝓝 1))
    (hscale : Tendsto scale atTop (𝓝 0)) (hne : ∀ᶠ N in atTop, scale N ≠ 0) :
    Tendsto (fun N => F (scale N * r) / scale N) atTop (𝓝 r) := by
  have harg : Tendsto (fun N => scale N * r) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hscale.mul_const r, by
      filter_upwards [hne] with N hN
      simpa using mul_ne_zero hN hr.ne'⟩
  have h := (hF.comp harg).mul_const r
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hne] with N hN
  change F (scale N * r) / (scale N * r) * r = F (scale N * r) / scale N
  field_simp [hN, hr.ne']

private theorem tendsto_radial (K : ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun N => S K N r) atTop (𝓝 r) := by
  have hcurv (L : ℝ) : Tendsto (fun N : ℝ => L / (N - 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_dimension_sub_one).const_mul L
  have hscale (L : ℝ) :
      Tendsto (fun N : ℝ => Real.sqrt (L / (N - 1))) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto 0).comp (hcurv L)
  have hpos (L : ℝ) (hL : 0 < L) : ∀ᶠ N : ℝ in atTop, 0 < L / (N - 1) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
    exact div_pos hL (sub_pos.2 hN)
  have hne (L : ℝ) (hL : 0 < L) :
      ∀ᶠ N : ℝ in atTop, Real.sqrt (L / (N - 1)) ≠ 0 :=
    (hpos L hL).mono fun _ hN => (Real.sqrt_pos.2 hN).ne'
  rcases lt_trichotomy K 0 with hK | rfl | hK
  · have hsinh : Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) := by
      have hd : HasDerivAt Real.sinh 1 0 := by simpa using Real.hasDerivAt_sinh 0
      exact hd.tendsto_slope.congr fun x => by simp [slope_def_field]
    refine (tendsto_scaled_radial hr hsinh (hscale (-K)) (hne (-K) (neg_pos.2 hK))).congr' ?_
    filter_upwards [hpos (-K) (neg_pos.2 hK)] with N hN
    have hneg : K / (N - 1) < 0 := by simpa [neg_div] using hN
    simp [S, s, Geo0701.ModelFunctions.s, P202.ConstantCurvaturePolarData.s,
      not_lt_of_gt hneg, hneg.ne, neg_div]
  · simp [S, s, Geo0701.ModelFunctions.s, P202.ConstantCurvaturePolarData.s]
  · refine (tendsto_scaled_radial hr Real.tendsto_sin_div_nhdsNE_zero
      (hscale K) (hne K hK)).congr' ?_
    filter_upwards [hpos K hK] with N hN
    simp [S, s, Geo0701.ModelFunctions.s, P202.ConstantCurvaturePolarData.s, hN]

/-- The distortion coefficient at fixed curvature, time and radius converges
to the time parameter as the real dimension tends to infinity. -/
theorem tendsto_tau (K t r : ℝ) (ht : 0 < t) (_ht₁ : t < 1) (hr : 0 ≤ r) :
    Tendsto (fun N : ℝ => tau K N t r) atTop (𝓝 (ENNReal.ofReal t)) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [tau]
  have hratio : Tendsto (fun N : ℝ => S K N (t * r) / S K N r) atTop (𝓝 t) := by
    have h := (tendsto_radial K (mul_pos ht hr)).div (tendsto_radial K hr) hr.ne'
    change Tendsto (fun N => S K N (t * r) / S K N r) atTop (𝓝 ((t * r) / r)) at h
    simpa [hr.ne'] using h
  have hinv : Tendsto (fun N : ℝ => 1 / N) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero :
      Tendsto (fun N : ℝ => N⁻¹) atTop (𝓝 0))
  have hpow₀ := (tendsto_const_nhds (x := t)).rpow hinv (Or.inl ht.ne')
  have hexp : Tendsto (fun N : ℝ => 1 - 1 / N) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  have hpow₁ := hratio.rpow hexp (Or.inl ht.ne')
  have hreal : Tendsto
      (fun N : ℝ => t ^ (1 / N) * (S K N (t * r) / S K N r) ^ (1 - 1 / N))
      atTop (𝓝 t) := by
    simpa only [Real.rpow_zero, Real.rpow_one, one_mul] using hpow₀.mul hpow₁
  refine ((ENNReal.continuous_ofReal.tendsto t).comp hreal).congr' ?_
  filter_upwards [eventually_below_cutoff K r hr.le] with N hN
  simp [tau, hr.ne', not_le_of_gt hN]

end Geo05.MDimensionLimit

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MZeroLyapunov
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LowerLyapunov

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M141
open Filter
open scoped ENNReal Topology

namespace YeChenExp

private theorem tendsto_const_add_mul_log_div (A β : ℝ) :
    Tendsto (fun n : ℕ => (A + β * Real.log (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero] using
    (tendsto_const_div_atTop_nhds_zero_nat A).add (hlog.const_mul β)

theorem singular_orbit_zero_lyapunov_conditional
    (scale : Specs.YeChenExp.M141.singular_orbit_scale_type) :
    Specs.YeChenExp.MZeroLyapunov.singular_orbit_zero_lyapunov_type := by
  intro c μ Γ hregime hΓ
  obtain ⟨δ, C, β, hδ, hC, hβ, hscale, _⟩ := scale c μ Γ hregime hΓ
  have hc : c ≠ 0 := hregime.1.1
  have hnoattracting : ¬ Specs.YeChenExp.Exp.Hyperbolic ⟨c, hc⟩ := by
    rintro ⟨p, z, hperiod, hattract⟩
    exact (not_lt_of_gt (hregime.1.2.2.1 p z hperiod).2) hattract
  have hpoly (n : ℕ) (hn : 1 ≤ n) :
      δ * (n : ℝ) ^ (-β) ≤ (Specs.YeChenExp.Exp.b c n).toReal :=
    let ⟨_, _, _, _, _, _, _, _, _, hbound⟩ := hscale n hn
    hbound
  have hlower := lower_lyapunov hnoattracting hδ hβ fun n hn =>
    (ENNReal.ofReal_le_ofReal (hpoly n hn)).trans ENNReal.ofReal_toReal_le
  let u := fun n : ℕ => Real.log ‖Specs.YeChenExp.Exp.D c n‖ / (n : ℝ)
  let v := fun n : ℕ => (Real.log (C / δ) + β * Real.log 2 + β * Real.log (n : ℝ)) / (n : ℝ)
  have hupper : ∀ᶠ n in atTop, u n ≤ v n := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hn)
    have hn1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
    have ⟨_, _, _, _, hderivative, _, _, _, _, _⟩ := hscale (n + 1) hn1
    have hNpos : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    have hrpow : 0 < ((n + 1 : ℕ) : ℝ) ^ β := Real.rpow_pos_of_pos hNpos _
    have hprod := (mul_le_mul_of_nonneg_right
      (hpoly (n + 1) hn1) (norm_nonneg (Specs.YeChenExp.Exp.D c n))).trans
      (hderivative n (Nat.lt_succ_self n))
    rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_mul_eq_mul_div,
      div_le_iff₀ hrpow] at hprod
    have hnorm : ‖Specs.YeChenExp.Exp.D c n‖ ≤ C / δ * ((n + 1 : ℕ) : ℝ) ^ β := by
      calc
        ‖Specs.YeChenExp.Exp.D c n‖ ≤ (C * ((n + 1 : ℕ) : ℝ) ^ β) / δ :=
          (le_div_iff₀ hδ).2 (by simpa only [mul_comm _ δ] using hprod)
        _ = C / δ * ((n + 1 : ℕ) : ℝ) ^ β := by ring
    have hDpos : 0 < ‖Specs.YeChenExp.Exp.D c n‖ := by
      rw [norm_pos_iff]
      change deriv (YeChenExp.f c)^[n] 0 ≠ 0
      rw [(hasDerivAt_iterate c n 0).deriv]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => iterate_ne_zero hc (Nat.succ_pos j) 0
    have hlog := Real.log_le_log hDpos hnorm
    rw [Real.log_mul (div_pos hC hδ).ne' hrpow.ne', Real.log_rpow hNpos] at hlog
    have hshift : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
      apply Real.log_le_log hNpos
      have hnreal : 1 ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast
      linarith
    rw [Real.log_mul (by norm_num) hnpos.ne'] at hshift
    apply div_le_div_of_nonneg_right _ hnpos.le
    exact hlog.trans (by linarith [mul_le_mul_of_nonneg_left hshift hβ.le])
  have hv : Tendsto v atTop (𝓝 0) :=
    tendsto_const_add_mul_log_div _ _
  have hv' : Tendsto (fun n => (v n : EReal)) atTop (𝓝 0) := by
    simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr hv
  have hlimsup : limsup (fun n => (u n : EReal)) atTop ≤ 0 := by
    rw [← hv'.limsup_eq]
    exact limsup_le_limsup (hupper.mono fun _ h => EReal.coe_le_coe_iff.mpr h)
  have hlimit : Tendsto (fun n => (u n : EReal)) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le hlower hlimsup
  exact EReal.tendsto_coe.mp (by simpa only [EReal.coe_zero] using hlimit)

end YeChenExp

theorem _root_.«YeChenExp».«singular_orbit_zero_lyapunov» : _root_.«Specs».«YeChenExp».«MZeroLyapunov».«singular_orbit_zero_lyapunov_type» :=
  @_root_.«YeChenExp».«singular_orbit_zero_lyapunov_conditional» (@_root_.«YeChenExp».«singular_orbit_scale»)

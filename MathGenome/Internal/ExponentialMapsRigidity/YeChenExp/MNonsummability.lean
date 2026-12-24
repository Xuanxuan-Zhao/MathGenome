import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M142
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MNonsummability

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M142
open Filter
open scoped BigOperators

namespace YeChenExp

open Specs.YeChenExp

private theorem norm_orbit_pos {c : ℂ} (hc : c ≠ 0) {d : ℕ} (hd : 1 ≤ d) :
    0 < ‖Exp.a c d‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [norm_pos_iff, Exp.a, Function.iterate_succ_apply', Exp.f]
  exact mul_ne_zero hc (Complex.exp_ne_zero _)

private theorem return_time_gt_of_small_radius {c : ℂ} (hc : c ≠ 0)
    {C : ℝ} (hC : 0 < C) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (r : ℝ) (d : ℕ), r < δ → 1 ≤ d → ‖Exp.a c d‖ ≤ C * r → N < d := by
  induction N with
  | zero =>
      exact ⟨1, zero_lt_one, fun _ _ _ hd _ => hd⟩
  | succ N ih =>
      obtain ⟨δ, hδ, hprefix⟩ := ih
      have ha : 0 < ‖Exp.a c (N + 1)‖ :=
        norm_orbit_pos hc (Nat.succ_pos N)
      refine ⟨min δ (‖Exp.a c (N + 1)‖ / C), lt_min hδ (div_pos ha hC), ?_⟩
      intro r d hr hd hbound
      have hlate := hprefix r d (hr.trans_le (min_le_left _ _)) hd hbound
      have hne : d ≠ N + 1 := by
        rintro rfl
        have hr' := (lt_div_iff₀ hC).1 (hr.trans_le (min_le_right _ _))
        exact (not_lt_of_ge hbound) (by simpa only [mul_comm r C] using hr')
      omega

theorem reciprocalDerivative_diverges_conditional
    (hReturn : M142.return_with_halfPlaneLift_type) :
    MNonsummability.reciprocalDerivative_diverges_type := by
  intro c μ Γ hregime hboundary
  obtain ⟨s₀, L, C, hs₀, hL, hC, K, _, _, hscale⟩ := hReturn c μ Γ hregime hboundary
  have hprefix := return_time_gt_of_small_radius hregime.1.1 hC
  have hreturns (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ d : ℕ, N < d ∧ ‖Exp.a c d‖ < ε ∧
        L ≤ ‖Exp.D c d‖ ∧ ‖Exp.D c d‖ ≤ C ∧ C⁻¹ ≤ ‖Exp.D c d‖⁻¹ := by
    obtain ⟨δ, hδ, hlate⟩ := hprefix N
    let s := min s₀ (min (δ / C) (ε / (C * C))) / 2
    have hs : 0 < s := by
      exact div_pos (lt_min hs₀ (lt_min (div_pos hδ hC) (div_pos hε (mul_pos hC hC))))
        (by norm_num)
    have hs_min : s < min s₀ (min (δ / C) (ε / (C * C))) := by
      dsimp [s] at hs ⊢
      linarith
    obtain ⟨p, d, _, hd, _, _, hr, _, _, ha, hDlo, hDhi, _⟩ :=
      hscale s hs (hs_min.trans_le (min_le_left _ _))
    have hsδ : s < δ / C :=
      hs_min.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hsε : s < ε / (C * C) :=
      hs_min.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hrδ : ‖Exp.a c p‖ < δ :=
      hr.trans_lt (by simpa only [mul_comm s C] using (lt_div_iff₀ hC).1 hsδ)
    have haε : ‖Exp.a c d‖ < ε := by
      calc
        ‖Exp.a c d‖ ≤ C * ‖Exp.a c p‖ := ha
        _ ≤ C * (C * s) := mul_le_mul_of_nonneg_left hr hC.le
        _ = s * (C * C) := by ring
        _ < ε := (lt_div_iff₀ (mul_pos hC hC)).1 hsε
    exact ⟨d, hlate _ d hrδ hd ha, haε, hDlo, hDhi, inv_anti₀ (hL.trans_le hDlo) hDhi⟩
  refine ⟨L, C, hL, hC, hprefix, hreturns, ?_⟩
  refine (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun j => inv_nonneg.mpr (norm_nonneg (Exp.D c (j + 1))))).mp ?_
  intro hsum
  have hsmall : ∀ᶠ j : ℕ in atTop, ‖Exp.D c (j + 1)‖⁻¹ < C⁻¹ :=
    hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (inv_pos.mpr hC))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  obtain ⟨d, hd, _, _, _, hrecip⟩ := hreturns N 1 zero_lt_one
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact (not_lt_of_ge hrecip) (hN j (by omega))

end YeChenExp

theorem _root_.«YeChenExp».«reciprocalDerivative_diverges» : _root_.«Specs».«YeChenExp».«MNonsummability».«reciprocalDerivative_diverges_type» :=
  @_root_.«YeChenExp».«reciprocalDerivative_diverges_conditional» (@_root_.«YeChenExp».«return_with_halfPlaneLift»)

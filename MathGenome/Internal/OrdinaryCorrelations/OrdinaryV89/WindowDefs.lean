import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.WindowDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs

open Filter
open scoped BigOperators Topology

namespace OrdinaryV89

noncomputable section

namespace WindowDefs

abbrev logWindow := OrdinaryV89.logWindow
abbrev logAverage := OrdinaryV89.logAverage
abbrev logWindows := OrdinaryV89.logWindows
abbrev UniformLogConvergence := OrdinaryV89.UniformLogConvergence

end WindowDefs

theorem mem_logWindow : WindowDefsSpec.memLogWindowStatement := by
  intro X W n
  simp only [logWindow, Finset.mem_Ioc]
  constructor
  · rintro ⟨hleft, hright⟩
    have hn : 0 < n := (Nat.zero_le _).trans_lt hleft
    exact ⟨hn, (Nat.floor_lt' hn.ne').mp hleft, (Nat.le_floor_iff' hn.ne').mp hright⟩
  · rintro ⟨hn, hleft, hright⟩
    exact ⟨(Nat.floor_lt' hn.ne').mpr hleft, Nat.le_floor hright⟩

theorem logAverage_mul : WindowDefsSpec.logAverageMulStatement := by
  intro x R hR a
  have hx : R * x / R = x := by rw [mul_comm R x, mul_div_cancel_right₀ _ hR]
  simp only [logAverage, logWindow, hx]
  norm_cast

theorem eventually_logWindows : WindowDefsSpec.eventuallyLogWindowsStatement := by
  intro P
  rw [logWindows, eventually_inf_principal, eventually_comap, eventually_atTop]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨max 2 c, le_max_left _ _, fun X W hW hWX => ?_⟩
    exact hc W ((le_max_right _ _).trans hW) (X, W) rfl
      ⟨(le_max_left _ _).trans hW, hWX⟩
  · rintro ⟨c, _, hc⟩
    refine ⟨c, fun W hW p hp hadm => ?_⟩
    exact hc p.1 p.2 (hp.symm ▸ hW) hadm.2

theorem uniformLogConvergence_iff : WindowDefsSpec.uniformLogConvergenceIffStatement := by
  intro a L
  simp only [UniformLogConvergence, Metric.tendsto_nhds, dist_eq_norm]
  refine forall_congr' fun ε => imp_congr_right fun _ => ?_
  exact eventually_logWindows (fun X W => ‖logAverage X W a - L‖ < ε)

theorem logAverage_endpoint : WindowDefsSpec.logAverageEndpointStatement := by
  classical
  intro X W a
  have hfilter :
      (LocalUniformity.logWindow X W).filter (fun n : ℕ => ¬ (n : ℝ) = X / W) =
        logWindow X W := by
    ext n
    rw [Finset.mem_filter, LocalUniformity.mem_logWindow, mem_logWindow]
    constructor
    · rintro ⟨⟨hn, hleft, hright⟩, hne⟩
      exact ⟨hn, lt_of_le_of_ne hleft (Ne.symm hne), hright⟩
    · rintro ⟨hn, hleft, hright⟩
      exact ⟨⟨hn, hleft.le, hright⟩, hleft.ne'⟩
  have hsum := Finset.sum_filter_add_sum_filter_not (LocalUniformity.logWindow X W)
    (fun n : ℕ => (n : ℝ) = X / W) (fun n => a n / (n : ℂ))
  rw [hfilter] at hsum
  rw [LocalUniformity.logAverage, logAverage, ← hsum, add_div, add_sub_cancel_right]

theorem logAverage_endpoint_bound : WindowDefsSpec.logAverageEndpointBoundStatement := by
  intro X W a C hC ha hW
  rw [logAverage_endpoint]
  let s := (LocalUniformity.logWindow X W).filter (fun n : ℕ => (n : ℝ) = X / W)
  change ‖(∑ n ∈ s, a n / (n : ℂ)) / (log W : ℂ)‖ ≤ C / log W
  have hlog : 0 < log W := Real.log_pos hW
  by_cases hs : s.Nonempty
  · obtain ⟨n, hn⟩ := hs
    have hsingle : s = {n} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hn, fun m hm => ?_⟩
      exact Nat.cast_injective
        (((Finset.mem_filter.mp hm).2.trans (Finset.mem_filter.mp hn).2.symm) :
          (m : ℝ) = (n : ℝ))
    have hnpos := ((LocalUniformity.mem_logWindow X W n).mp (Finset.mem_filter.mp hn).1).1
    have hnone : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hnpos)
    rw [hsingle, Finset.sum_singleton, norm_div, norm_div, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog]
    apply div_le_div_of_nonneg_right _ hlog.le
    exact (div_le_self (norm_nonneg _) hnone).trans (ha n hnpos)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, zero_div, norm_zero]
    exact div_nonneg hC hlog.le

theorem uniformLogConvergence_companion :
    WindowDefsSpec.uniformLogConvergenceCompanionStatement := by
  intro a L C hC ha
  have hW : Tendsto (Prod.snd : ℝ × ℝ → ℝ) logWindows atTop :=
    tendsto_iff_comap.mpr inf_le_left
  have herr : Tendsto
      (fun p : ℝ × ℝ => LocalUniformity.logAverage p.1 p.2 a - logAverage p.1 p.2 a)
      logWindows (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hW.eventually_gt_atTop 1,
      (Real.tendsto_log_atTop.comp hW).eventually_gt_atTop (C / ε)] with p hp hlarge
    have hlog : 0 < log p.2 := Real.log_pos hp
    have hsmall : C / log p.2 < ε := by
      rw [div_lt_iff₀ hlog, mul_comm, ← div_lt_iff₀ hε]
      exact hlarge
    simpa only [dist_zero_right] using
      (logAverage_endpoint_bound p.1 p.2 a C hC ha hp).trans_lt hsmall
  change Tendsto (fun p : ℝ × ℝ => logAverage p.1 p.2 a) logWindows (𝓝 L) ↔ _
  constructor
  · intro h
    simpa only [sub_add_cancel, zero_add] using herr.add h
  · intro h
    simpa only [sub_sub_cancel, sub_zero] using h.sub herr

end
end OrdinaryV89

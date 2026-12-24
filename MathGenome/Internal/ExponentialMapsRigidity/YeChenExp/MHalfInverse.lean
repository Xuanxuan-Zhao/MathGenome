import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MHalfInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.Contractible

open Set Function Filter
open scoped ENNReal

namespace YeChenExp

abbrev returnHalfPlane := Specs.YeChenExp.MHalfInverse.returnHalfPlane

theorem mem_returnHalfPlane_iff : Specs.YeChenExp.MHalfInverse.mem_returnHalfPlane_iff_type := by
  intro c hc M hM w
  change w.re < Real.log (M / ‖c‖) ↔ ‖c * Complex.exp w‖ < M
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  rw [Real.lt_log_iff_exp_lt (div_pos hM hcpos), lt_div_iff₀ hcpos, norm_mul,
    Complex.norm_exp, mul_comm (Real.exp w.re)]

private theorem orbit_not_mem_returnHalfPlane {c : ℂ} (hc : c ≠ 0)
    {M : ℝ} (hM : 0 < M) {n j : ℕ} (hn : ENNReal.ofReal M ≤ b c n)
    (hj : j < n) : a c j ∉ returnHalfPlane c M := by
  intro ha
  have hsmall : ‖f c (a c j)‖ < M := (mem_returnHalfPlane_iff hc hM).mp ha
  have hsucc : a c (j + 1) = f c (a c j) := iterate_succ_apply' (f c) j 0
  rw [← hsucc] at hsmall
  have hmin : b c n ≤ ENNReal.ofReal ‖a c (j + 1)‖ :=
    Finset.inf_le (Finset.mem_Icc.mpr ⟨Nat.succ_pos j, Nat.succ_le_of_lt hj⟩)
  exact (not_lt_of_ge (hn.trans hmin)) ((ENNReal.ofReal_lt_ofReal_iff hM).mpr hsmall)

theorem exists_halfPlaneInverse : Specs.YeChenExp.MHalfInverse.exists_halfPlaneInverse_type := by
  intro c hc M hM k hk hmin w x hw hx
  have hconv : Convex ℝ (returnHalfPlane c M) := convex_halfSpace_re_lt _
  have hopen : IsOpen (returnHalfPlane c M) :=
    isOpen_lt Complex.continuous_re continuous_const
  have hne : (returnHalfPlane c M).Nonempty := ⟨w, hw⟩
  let : ContractibleSpace (returnHalfPlane c M) := hconv.contractibleSpace hne
  obtain ⟨g, hg, homit, _⟩ := MarkedLog.exists_markedInverseBranch hc
    ⟨hne, hopen, hconv.isPreconnected⟩ inferInstance
    (fun j hj => orbit_not_mem_returnHalfPlane hc hM hmin hj) hw hx
  refine ⟨g, hg, ?_, ?_⟩
  · intro hkmin
    exact homit (orbit_not_mem_returnHalfPlane hc hM hkmin
      (Nat.sub_lt hk Nat.one_pos))
  · intro V h hV hwV hh hright hmark
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hV.inter hopen) w ⟨hwV, hw⟩
    have hballV : Metric.ball w r ⊆ V := fun z hz => (hball hz).1
    have hballH : Metric.ball w r ⊆ returnHalfPlane c M := fun z hz => (hball hz).2
    have hgc : ContinuousOn g (returnHalfPlane c M) :=
      fun z hz => (hg.2.2.1.1.2 z hz).continuousAt.continuousWithinAt
    have heq := MarkedLog.iterate_lifts_eqOn hc (k - 1) (convex_ball w r).isPreconnected
      (Metric.mem_ball_self hr) (hh.mono hballV) (hgc.mono hballH)
      (fun z hz => (hright (hballV hz)).trans (hg.2.2.2 (hballH hz)).symm)
      (hmark.trans hg.2.1.symm)
    exact Filter.mem_of_superset (Metric.ball_mem_nhds w hr) heq

end YeChenExp

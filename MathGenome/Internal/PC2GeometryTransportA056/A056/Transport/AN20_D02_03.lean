import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_D02_02
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D02_03
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory Set Real
noncomputable section
namespace A056.OT

private lemma threshold_lt_one (d : ℕ) : (d : ℝ) / (d + 2) < 1 := by
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma entropyNegativeBound {q : ℝ} (hq : q < 1) (r : ℝ) (hr : 0 ≤ r) :
    max (-(r * log r)) 0 ≤ (1 - q)⁻¹ * (r + r ^ q) := by
  have hp := sub_pos.mpr hq
  refine max_le ?_ (by positivity)
  rcases hr.eq_or_lt with h|h
  · subst r
    simp only [zero_mul, neg_zero]
    positivity
  rw [inv_mul_eq_div, le_div_iff₀ hp]
  have hh := log_le_sub_one_of_pos (rpow_pos_of_pos h (q - 1))
  rw [log_rpow h, rpow_sub_one h.ne'] at hh
  have he := mul_le_mul_of_nonneg_left hh hr
  rw [mul_sub, mul_div_cancel₀ _ h.ne'] at he
  nlinarith

private lemma negScale {s : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ s f)
    {c : ℝ} (hc : c ≤ 0) : ConvexOn ℝ s (fun x => c * f x) := by
  apply (hf.smul (neg_nonneg.mpr hc)).neg.congr
  intro x _
  simp

theorem boltzmannCriterion : Spec.boltzmannCriterion := by
  intro d hd
  obtain ⟨q, hq, h1⟩ := exists_between (threshold_lt_one d)
  refine ⟨continuous_mul_log.continuousOn, convexOn_mul_log, zero_mul _, ?_,
    _, q, hq, h1, entropyNegativeBound h1⟩
  have he (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      x ^ d * ((x ^ d)⁻¹ * log ((x ^ d)⁻¹)) = -(d : ℝ) * log x := by
    have hp : 0 < x := hx
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, log_inv, log_pow, neg_mul]
  constructor
  · exact (negScale strictConcaveOn_log_Ioi.concaveOn
      (neg_nonpos.mpr (Nat.cast_nonneg d))).congr (fun x hx => (he x hx).symm)
  · intro x hx y hy hxy
    simp only [he x hx, he y hy]
    exact mul_le_mul_of_nonpos_left (log_le_log hx hxy) (by simp)

private lemma convexNegativePower {p : ℝ} (hp : p ≤ 0) :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ => x ^ p) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : 0 < a • x + b • y := (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  have h := (negScale strictConcaveOn_log_Ioi.concaveOn hp).2 hx hy ha hb hab
  dsimp only
  rw [rpow_def_of_pos hz, rpow_def_of_pos (show 0 < x from hx),
    rpow_def_of_pos (show 0 < y from hy), mul_comm _ p, mul_comm (log x) p, mul_comm (log y) p]
  exact (exp_le_exp.mpr h).trans (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)

private lemma powerPsi {d : ℕ} {m : ℝ} (hd : 1 ≤ d) (hm : m ≠ 1)
    (ht : 1 - 1 / (d : ℝ) ≤ m) :
    let Ψ := fun s : ℝ => s ^ d * (((s ^ d)⁻¹) ^ m / (m - 1))
    ConvexOn ℝ (Ioi 0) Ψ ∧ AntitoneOn Ψ (Ioi 0) := by
  let p := (d : ℝ) * (1 - m)
  have dp : 0 < (d : ℝ) := by exact_mod_cast hd
  have he (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) :
      x ^ d * (((x ^ d)⁻¹) ^ m / (m - 1)) = (m - 1)⁻¹ * x ^ p := by
    have xp : 0 < x := hx
    unfold p
    rw [rpow_natCast_mul xp.le, rpow_sub (pow_pos xp d), rpow_one,
      inv_rpow (pow_pos xp d).le]
    simp only [div_eq_mul_inv]
    ring
  dsimp only
  suffices H : ConvexOn ℝ (Ioi 0) (fun x : ℝ => (m - 1)⁻¹ * x ^ p) ∧
      AntitoneOn (fun x : ℝ => (m - 1)⁻¹ * x ^ p) (Ioi 0) by
    refine ⟨H.1.congr (fun x hx => (he x hx).symm), ?_⟩
    intro x hx y hy hxy
    simp only [he x hx, he y hy]
    exact H.2 hx hy hxy
  rcases hm.lt_or_gt with h|h
  · have hp : 0 ≤ p := mul_nonneg dp.le (sub_nonneg.mpr h.le)
    have hp' : p ≤ 1 := by
      have hh : 1 - m ≤ 1 / (d : ℝ) := by linarith
      unfold p
      rw [mul_comm]
      exact (le_div_iff₀ dp).mp hh
    have hn := inv_nonpos.mpr (sub_nonpos.mpr h.le)
    refine ⟨negScale ((Real.concaveOn_rpow hp hp').subset Ioi_subset_Ici_self
      (convex_Ioi _)) hn, ?_⟩
    intro x hx y hy hxy
    exact mul_le_mul_of_nonpos_left (rpow_le_rpow (le_of_lt hx) hxy hp) hn
  · have hp : p ≤ 0 := mul_nonpos_of_nonneg_of_nonpos dp.le (sub_nonpos.mpr h.le)
    have hn := inv_nonneg.mpr (sub_nonneg.mpr h.le)
    refine ⟨(convexNegativePower hp).smul hn, ?_⟩
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos hx hxy hp) hn

theorem powerCriterion : Spec.powerCriterion := by
  intro d hd m hm ht hq
  have mp : 0 < m := lt_of_le_of_lt (by positivity) hq
  refine ⟨((Real.continuous_rpow_const mp.le).div_const _).continuousOn, ?_,
    by simp only [Real.zero_rpow mp.ne', zero_div], powerPsi hd hm ht, ?_⟩
  · simp_rw [div_eq_inv_mul]
    rcases hm.lt_or_gt with h|h
    · exact negScale (Real.concaveOn_rpow mp.le h.le) (inv_nonpos.mpr (sub_nonpos.mpr h.le))
    · exact (convexOn_rpow h.le).smul (inv_nonneg.mpr (sub_nonneg.mpr h.le))
  · rcases hm.lt_or_gt with h|h
    · refine ⟨(1 - m)⁻¹, m, hq, h, fun r hr => ?_⟩
      have hp := sub_pos.mpr h
      refine max_le ?_ (by positivity)
      rw [← div_neg_eq_neg_div, neg_sub, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr) (by positivity)
    · obtain ⟨q, hq', h1⟩ := exists_between (threshold_lt_one d)
      refine ⟨0, q, hq', h1, fun r hr => ?_⟩
      rw [zero_mul]
      exact max_le (neg_nonpos.mpr (div_nonneg (rpow_nonneg hr _) (sub_nonneg.mpr h.le))) le_rfl

theorem entropy_eq_internalEnergy {d : ℕ} (μ : Pp (E d) 2 (by norm_num)) :
    entropy μ.law = internalEnergy (fun r => r * log r) μ := rfl

private lemma acOfEntropy {d : ℕ} (μ : Pp (E d) 2 (by norm_num))
    (h : entropy μ.law ≠ ⊤) : (μ.law : Measure (E d)) ≪ volume := by
  by_contra hn
  apply h
  rw [entropy_eq_internalEnergy]
  exact ite_eq_right hn

theorem entropyDisplacement : Spec.entropyDisplacement := by
  intro d hd μ ν γ hμ hν hg
  obtain ⟨hu, hc, hz, ⟨hv, ha⟩, C, q, hq, h1, hb⟩ := boltzmannCriterion hd
  exact mccann hd hu hc hz hv ha hq h1 hb μ ν γ (acOfEntropy μ hμ) (acOfEntropy ν hν) hg

end A056.OT

import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NullSequences
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NullDual
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith

open Filter
open scoped Topology ENNReal
universe u v
namespace JointAnalysis.AN08
variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private theorem norm_le_of_re_bound (f : X →L[𝕜] 𝕜) (C : ℝ)
    (h : ∀ x, ‖x‖ ≤ 1 → RCLike.re (f x) ≤ C) : ‖f‖ ≤ C := by
  have hC : 0 ≤ C := by simpa using h 0 (by simp)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro x hx
  by_cases hz : f x = 0
  · simpa [hz] using hC
  let a : 𝕜 := (‖f x‖ : 𝕜) / f x
  have ha : ‖a • x‖ ≤ 1 := by
    simp [norm_smul, a, hx, div_self (norm_ne_zero_iff.mpr hz)]
  have H := h _ ha
  rw [map_smul, smul_eq_mul, show a * f x = (‖f x‖ : 𝕜) from div_mul_cancel₀ _ hz,
    RCLike.ofReal_re] at H
  exact H

private theorem finite_bound (L : C0 𝕜 X →L[𝕜] 𝕜) (s : Finset ℕ)
    (y : C0 𝕜 X) (hy : ‖y‖ ≤ 1) (hzero : ∀ j ∈ s, y.val j = 0) :
    (∑ j ∈ s, ‖L.comp (nullSingle 𝕜 X j)‖) + RCLike.re (L y) ≤ ‖L‖ := by
  induction s using Finset.induction_on generalizing y with
  | empty =>
    simpa using (RCLike.re_le_norm (L y)).trans
      ((L.le_opNorm y).trans (mul_le_of_le_one_right (norm_nonneg _) hy))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_assoc, ← le_sub_iff_add_le]
    apply norm_le_of_re_bound
    intro x hx
    have hs := (nullSequences_identification 𝕜 X).2.2 i x
    have hcoord (j : ℕ) :
        (y + nullSingle 𝕜 X i x).val j = y.val j + if j = i then x else 0 :=
      congrArg (y.val j + ·) (hs.2 j)
    have hb : ‖y + nullSingle 𝕜 X i x‖ ≤ 1 := by
      apply lp.norm_le_of_forall_le' 1
      intro j
      change ‖(y + nullSingle 𝕜 X i x).val j‖ ≤ 1
      rw [hcoord]
      by_cases hj : j = i
      · subst j
        simpa [hzero i (by simp)] using hx
      · simpa [hj] using (lp.norm_apply_le_norm ENNReal.top_ne_zero y.val j).trans hy
    have H := ih _ hb (by
      intro j hj
      rw [hcoord, ite_eq_right (show j ≠ i from fun e => hi (e ▸ hj)), add_zero]
      exact hzero j (Finset.mem_insert_of_mem hj))
    rw [map_add, map_add] at H
    rw [ContinuousLinearMap.comp_apply]
    linarith

theorem nullSingle_hasSum (v : C0 𝕜 X) :
    HasSum (fun j => nullSingle 𝕜 X j (v.val j)) v := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hv : Tendsto (fun j => v.val j) atTop (𝓝 0) := v.property
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hv (ε / 2) (half_pos hε))
  filter_upwards [eventually_ge_atTop (Finset.range N)] with s hs
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  change ‖(∑ j ∈ s, nullSingle 𝕜 X j (v.val j)).val - v.val‖ ≤ ε / 2
  rw [Submodule.coe_sum]
  apply lp.norm_le_of_forall_le' (ε / 2)
  intro j
  change ‖((∑ i ∈ s, lp.single ∞ i (v.val i) : lp (fun _ : ℕ => X) ∞) - v.val) j‖ ≤ _
  simp only [lp.coeFn_sub, lp.coeFn_sum, lp.coeFn_single, Pi.sub_apply,
    Finset.sum_apply, Finset.sum_pi_single]
  by_cases hj : j ∈ s
  · simpa [hj] using (half_pos hε).le
  · have hn : N ≤ j := le_of_not_gt fun h => hj (hs (Finset.mem_range.mpr h))
    simpa [hj] using (hN j hn).le

theorem nullDual : NullSpec.DualRepresentation.{u,v} := by
  intro 𝕜 _ X _ _ _ L
  let f := fun j => L.comp (nullSingle 𝕜 X j)
  have hb (s : Finset ℕ) : ∑ j ∈ s, ‖f j‖ ≤ ‖L‖ := by
    simpa [f] using finite_bound L s 0 (by simp) (by intro j _; rfl)
  have hf : Summable (fun j => ‖f j‖) := summable_of_sum_le (fun _ => norm_nonneg _) hb
  refine ⟨f, fun _ => rfl, hf, hf.tsum_le_of_sum_le hb, fun v => ⟨?_, L.hasSum (nullSingle_hasSum v)⟩⟩
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j =>
    ((f j).le_opNorm (v.val j)).trans (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm ENNReal.top_ne_zero v.val j) (norm_nonneg _))) (hf.mul_right ‖v.val‖)

end JointAnalysis.AN08

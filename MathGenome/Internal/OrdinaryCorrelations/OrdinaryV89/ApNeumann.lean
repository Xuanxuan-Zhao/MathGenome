import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApNeumann
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecificLimits.Normed

namespace OrdinaryV89.ApNeumann

universe u

theorem operatorComplete : Specs.OperatorComplete.{u} := by
  intro H _ _ _
  infer_instance

theorem neumannSeries : Specs.NeumannSeries.{u} := by
  intro H _ _ _ A c hAc hc
  let : CompleteSpace (H →L[ℂ] H) := operatorComplete
  have hc₀ : 0 ≤ c := (norm_nonneg A).trans hAc
  have hA : ‖A‖ < 1 := hAc.trans_lt hc
  have hsum : Summable (fun j : ℕ => A ^ j) := summable_geometric_of_norm_lt_one hA
  refine ⟨∑' j : ℕ, A ^ j, hsum.hasSum, mul_neg_geom_series A hA,
    geom_series_mul_neg A hA, ?_⟩
  have hpow (j : ℕ) : ‖A ^ j‖ ≤ c ^ j := by
    induction j with
    | zero =>
      simp only [pow_zero]
      exact ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := H)
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul ih hAc (norm_nonneg A) (pow_nonneg hc₀ _))
  intro n
  have hmajorant : Summable (fun j : ℕ => c ^ (j + n)) :=
    (summable_nat_add_iff n).2 (summable_geometric_of_lt_one hc₀ hc)
  have hnorm : Summable (fun j : ℕ => ‖A ^ (j + n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hpow (j + n)) hmajorant
  calc
    ‖(∑' j : ℕ, A ^ j) - ∑ j ∈ Finset.range n, A ^ j‖ =
        ‖∑' j : ℕ, A ^ (j + n)‖ := by
          rw [← hsum.sum_add_tsum_nat_add n, add_sub_cancel_left]
    _ ≤ ∑' j : ℕ, ‖A ^ (j + n)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' j : ℕ, c ^ (j + n) := hnorm.tsum_le_tsum (fun j => hpow (j + n)) hmajorant
    _ = c ^ n / (1 - c) := by
      simp only [pow_add]
      rw [(summable_geometric_of_lt_one hc₀ hc).tsum_mul_right,
        tsum_geometric_of_lt_one hc₀ hc, div_eq_mul_inv, mul_comm]

end OrdinaryV89.ApNeumann

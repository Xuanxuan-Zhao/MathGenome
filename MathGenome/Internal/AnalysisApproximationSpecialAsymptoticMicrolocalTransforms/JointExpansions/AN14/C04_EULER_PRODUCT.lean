import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.DurfeeIdentity
import Batteries.Tactic.OpenPrivate

open Filter Topology
namespace JointExpansions.AN14
open private Durfee.factor_ne Durfee.step from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.DurfeeIdentity

namespace Euler
variable {Q : ℂ}

private noncomputable def term (Q x : ℂ) (k : ℕ) :=
  Q ^ (k * (k - 1) / 2) * x ^ k / qProd Q Q k

private lemma succ (Q x : ℂ) (k : ℕ) :
    term Q x (k+1) = (Q^k * x / (1 - Q^(k+1))) * term Q x k := by
  have he : (k+1) * (k+1-1) / 2 = k * (k-1) / 2 + k := by
    cases k with
    | zero => decide
    | succ n =>
      simp only [Nat.add_sub_cancel]
      rw [show (n+1+1)*(n+1) = (n+1)*n + 2*(n+1) by ring]
      omega
  unfold term
  rw [he, pow_add, pow_succ x, Durfee.step]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private lemma summable (hQ : ‖Q‖ < 1) (x : ℂ) : Summable (term Q x) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have ht : Tendsto (fun k : ℕ => Q^k * x / (1 - Q^(k+1))) atTop (𝓝 0) := by
    simpa [Function.comp_def, Pi.div_def] using (hp.mul_const x).div
      (tendsto_const_nhds (x := (1 : ℂ)) |>.sub (hp.comp (tendsto_add_atTop_nat 1)))
      (by simp)
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  filter_upwards [ht.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < (1:ℝ)/2 by simp))] with k hk
  rw [succ, norm_mul]
  exact mul_le_mul_of_nonneg_right (le_of_lt hk) (norm_nonneg _)

private lemma scale (Q x y : ℂ) (k : ℕ) :
    term Q (y*x) k = y^k * term Q x k := by
  unfold term
  rw [mul_pow]
  ring

private lemma shift (hQ : ‖Q‖ < 1) (x : ℂ) :
    ∑' k, term Q x k = (1+x) * ∑' k, term Q (Q*x) k := by
  have he (k : ℕ) : term Q x (k+1) - term Q (Q*x) (k+1) = x * term Q (Q*x) k := by
    rw [scale, ← one_sub_mul, succ, scale]
    have hn := Durfee.factor_ne hQ k
    field_simp
  rw [add_mul, one_mul, add_comm, ← sub_eq_iff_eq_add]
  have hs := (summable hQ x).sub (summable hQ (Q*x))
  rw [← (summable hQ x).tsum_sub (summable hQ (Q*x)), hs.tsum_eq_zero_add]
  simp only [he, tsum_mul_left]
  simp [term]

private lemma limit (hQ : ‖Q‖ < 1) (x : ℂ) :
    Tendsto (fun n : ℕ => ∑' k, term Q (Q^n*x) k) atTop (𝓝 1) := by
  have hz : ∑' k, term Q 0 k = 1 := by
    rw [tsum_eq_single 0]
    · simp [term, qProd, Specs.qProd]
    · intro k hk
      simp [term, hk]
  rw [← hz]
  refine tendsto_tsum_of_dominated_convergence (f := fun n => term Q (Q^n*x))
    (summable hQ x).norm ?_ (Eventually.of_forall ?_)
  · intro k
    have hc : Continuous (fun y => term Q y k) := by
      unfold term
      fun_prop
    exact (hc.tendsto 0).comp (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).mul_const x)
  · intro n k
    rw [scale, norm_mul, norm_pow, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hQ.le))

private lemma expansion (hQ : ‖Q‖ < 1) (x : ℂ) :
    ∑' k, term Q x k = qProdInf (-x) Q := by
  have he (n : ℕ) : qProd (-x) Q n * (∑' k, term Q (Q^n*x) k) = ∑' k, term Q x k := by
    induction n with
    | zero => simp [qProd, Specs.qProd]
    | succ n ih =>
      have hs : qProd (-x) Q (n+1) = qProd (-x) Q n * (1 + Q^n*x) := by
        simp [qProd, Specs.qProd, Finset.prod_range_succ, mul_comm x]
      rw [hs, mul_assoc, pow_succ', mul_assoc Q, ← shift hQ, ih]
  have ht := ((qProd_converges hQ).tendsto_at (Set.mem_univ (-x))).mul (limit hQ x)
  simp only [he, mul_one] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

end Euler

theorem eulerProduct {Q : ℂ} (hQ : ‖Q‖ < 1) (x : ℂ) :
    HasSum (fun k : ℕ => Q ^ (k * (k - 1) / 2) * x ^ k / qProd Q Q k)
      (qProdInf (-x) Q) ∧
    Summable (fun k : ℕ => ‖Q ^ (k * (k - 1) / 2) * x ^ k / qProd Q Q k‖) ∧
    HasSum (fun k : ℕ => Q ^ (k ^ 2) / (qProd Q Q k) ^ 2) (1 / qProdInf Q Q) ∧
    Summable (fun k : ℕ => ‖Q ^ (k ^ 2) / (qProd Q Q k) ^ 2‖) := by
  have hs := Euler.summable hQ x
  exact ⟨(Euler.expansion hQ x) ▸ hs.hasSum, hs.norm, durfeeIdentity hQ⟩

end JointExpansions.AN14

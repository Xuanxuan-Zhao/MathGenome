import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineEulerSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped BigOperators
open Finset

namespace OrdinaryV89.AffineEulerSum

/-- Absolute convergence from summable prime-power tails, with an exponential bound. -/
theorem summable_norm_div : AffineEulerSumSpec.summableNormDivStatement := by
  intro w hw hlocal hprimes
  let f (n : ℕ) : ℝ := ‖w n‖ / (n : ℝ)
  have hf (n : ℕ) : 0 ≤ f n := div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  have hf₁ : f 1 = 1 := by simp [f, hw.1]
  have hmul {m n : ℕ} (h : Nat.Coprime m n) : f (m * n) = f m * f n := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [f]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f]
    simp only [f, hw.2 m n hm hn h, norm_mul, Nat.cast_mul, div_mul_div_comm]
  let a (p : ℕ) : ℝ := ∑' j : ℕ, f (p ^ (j + 1))
  have ha (p : ℕ) : 0 ≤ a p := tsum_nonneg fun j ↦ hf _
  have hlocal' (p : ℕ) (hp : p.Prime) : Summable (fun j : ℕ ↦ f (p ^ j)) := by
    apply (summable_nat_add_iff 1).mp
    simpa only [f, Nat.cast_pow] using hlocal ⟨p, hp⟩
  have hprimes' : Summable (fun p : Nat.Primes ↦ a p) := by
    simpa only [a, f, Nat.cast_pow] using hprimes
  have hbound (N : ℕ) :
      (∑ d ∈ range N, f (d + 1)) ≤ Real.exp (∑' p : Nat.Primes, a p) := by
    let s := range (N + 1)
    -- Each integer in the partial sum has all its prime divisors in s.
    let e : Fin N ↪ Nat.factoredNumbers s :=
      ⟨fun d ↦ ⟨d.val + 1, Nat.mem_factoredNumbers_iff_forall_le.mpr
        ⟨Nat.succ_ne_zero _, fun p hp _ _ ↦ mem_range.mpr (by omega)⟩⟩,
        fun i j h ↦ Fin.ext (Nat.succ.inj (congrArg Subtype.val h))⟩
    have hEuler := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      hf₁ hmul (fun {p} hp ↦ by
        simpa only [Real.norm_of_nonneg (hf _)] using hlocal' p hp) s).2
    calc
      (∑ d ∈ range N, f (d + 1)) = ∑ d ∈ univ.map e, f d := by
        rw [sum_map, ← Fin.sum_univ_eq_sum_range (fun d ↦ f (d + 1)) N]
        rfl
      _ ≤ ∑' d : Nat.factoredNumbers s, f d :=
        hEuler.summable.sum_le_tsum _ (fun d _ ↦ hf d)
      _ = ∏ p ∈ s with p.Prime, ∑' j : ℕ, f (p ^ j) := hEuler.tsum_eq
      _ = ∏ p ∈ s with p.Prime, (1 + a p) := by
        refine prod_congr rfl fun p hp ↦ ?_
        rw [(hlocal' p (mem_filter.mp hp).2).tsum_eq_zero_add, pow_zero, hf₁]
      _ ≤ ∏ p ∈ s with p.Prime, Real.exp (a p) := by
        exact prod_le_prod₀ (fun p _ ↦ add_nonneg zero_le_one (ha p))
          (fun p _ ↦ by simpa only [add_comm] using Real.add_one_le_exp (a p))
      _ = Real.exp (∑ p ∈ s.subtype Nat.Prime, a p) := by
        rw [Real.exp_sum, prod_subtype_eq_prod_filter (fun p ↦ Real.exp (a p))]
      _ ≤ Real.exp (∑' p : Nat.Primes, a p) :=
        Real.exp_le_exp.mpr
          (hprimes'.sum_le_tsum (ι := Nat.Primes) (s.subtype Nat.Prime) (fun p _ ↦ ha p))
  have hsum := summable_of_sum_range_le (fun d ↦ hf (d + 1)) hbound
  simpa only [f, Nat.cast_add, Nat.cast_one, a, Nat.cast_pow] using
    And.intro hsum (hsum.tsum_le_of_sum_range_le hbound)

end OrdinaryV89.AffineEulerSum

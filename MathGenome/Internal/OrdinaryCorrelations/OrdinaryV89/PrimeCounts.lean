import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PrimeCounts
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DyadicPrimes
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ordinary

open scoped BigOperators
open Finset Real
open LocalUniformity

namespace OrdinaryV89.PrimeCounts

theorem psiBound : PrimeCountsSpec.psiBoundStatement := Ordinary.psiBound

theorem piBound : PrimeCountsSpec.piBoundStatement := Ordinary.piBound

theorem weightedMertens : PrimeCountsSpec.weightedMertensStatement := Ordinary.weightedMertens

theorem reciprocalMertens : PrimeCountsSpec.reciprocalMertensStatement :=
  Ordinary.reciprocalMertens

theorem primeProduct : PrimeCountsSpec.primeProductStatement := Ordinary.primeProduct

private theorem higherPrimePowers_eq (x : ℝ) :
    (∑ n ∈ (Ioc 0 ⌊x⌋₊).filter (fun n : ℕ => ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n) = Chebyshev.psi x - Chebyshev.theta x := by
  have hprime :
      (∑ p ∈ (Ioc 0 ⌊x⌋₊).filter Nat.Prime, ArithmeticFunction.vonMangoldt p) =
        Chebyshev.theta x := by
    unfold Chebyshev.theta
    exact sum_congr rfl fun p hp => ArithmeticFunction.vonMangoldt_apply_prime
      (mem_filter.mp hp).2
  have hsplit := sum_filter_add_sum_filter_not (Ioc 0 ⌊x⌋₊) Nat.Prime
    (fun n => ArithmeticFunction.vonMangoldt n)
  rw [hprime, ← Chebyshev.psi] at hsplit
  linarith

theorem higherPrimePowers : PrimeCountsSpec.higherPrimePowersStatement := by
  have hlog4 : 0 < log 4 := log_pos (by norm_num)
  refine ⟨2 / log 4, by positivity, fun x hx => ?_⟩
  have hlog : log 4 ≤ log (2 * x) := log_le_log (by norm_num) (by linarith)
  have hlogx : log x ≤ log (2 * x) := log_le_log (by linarith) (by linarith)
  have hlogx_nonneg : 0 ≤ log x := log_nonneg (by linarith)
  have hsq : log x ≤ (log (2 * x)) ^ 2 / log 4 := by
    apply (le_div_iff₀ hlog4).2
    simpa only [pow_two] using mul_le_mul hlogx hlog hlog4.le
      (hlogx_nonneg.trans hlogx)
  calc
    _ = Chebyshev.psi x - Chebyshev.theta x := higherPrimePowers_eq x
    _ ≤ 2 * sqrt x * log x := Chebyshev.psi_sub_theta_le (by linarith)
    _ ≤ 2 * sqrt x * ((log (2 * x)) ^ 2 / log 4) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

theorem reciprocalPrimeInterval : PrimeCountsSpec.reciprocalPrimeIntervalStatement := by
  obtain ⟨B, C, hC, h⟩ := Ordinary.reciprocalMertens
  refine ⟨2 * C, by positivity, fun x y hx hxy => ?_⟩
  have hx2 : 2 ≤ x := by linarith
  have hy2 : 2 ≤ y := hx2.trans hxy
  have hlx : 0 < log x := log_pos (by linarith)
  have hlxy : log x ≤ log y := log_le_log (by linarith) hxy
  have hly : 0 < log y := hlx.trans_le hlxy
  have hsub : primesUpTo x ⊆ primesUpTo y := by
    intro p hp
    obtain ⟨hpp, hpx⟩ := (mem_primesUpTo x p).mp hp
    exact (mem_primesUpTo y p).mpr ⟨hpp, hpx.trans hxy⟩
  let R (t : ℝ) := ∑ p ∈ primesUpTo t, (p : ℝ)⁻¹
  have hsum : (∑ p ∈ primesUpTo y \ primesUpTo x, (p : ℝ)⁻¹) = R y - R x := by
    have hsplit : (∑ p ∈ primesUpTo y \ primesUpTo x, (p : ℝ)⁻¹) + R x = R y :=
      sum_sdiff hsub
    linarith
  rw [hsum, log_div hly.ne' hlx.ne']
  rw [show R y - R x - (log (log y) - log (log x)) =
    (R y - log (log y) - B) - (R x - log (log x) - B) by ring]
  calc
    _ ≤ |R y - log (log y) - B| + |R x - log (log x) - B| := abs_sub _ _
    _ ≤ C / log y + C / log x := add_le_add (h y hy2) (h x hx2)
    _ ≤ C / log x + C / log x :=
      add_le_add (div_le_div_of_nonneg_left hC hlx hlxy) le_rfl
    _ = 2 * C / log x := by ring

theorem dyadicPrimesHalfOpen : PrimeCountsSpec.dyadicPrimesHalfOpenStatement :=
  OrdinaryV89.dyadicPrimesHalfOpen

theorem dyadicPrimesAllEndpoints : PrimeCountsSpec.dyadicPrimesAllEndpointsStatement :=
  OrdinaryV89.dyadicPrimesAllEndpoints

theorem dyadicPrimes : PrimeCountsSpec.dyadicPrimesStatement := OrdinaryV89.dyadicPrimes

theorem primeTail : PrimeCountsSpec.primeTailStatement := by
  intro a ha
  obtain ⟨C, hC, h⟩ := Ordinary.primeTail a ha
  refine ⟨C, hC, fun y u hy hu hu₁ hau => ?_⟩
  have hlog : 0 < log y := pos_of_mul_pos_right (ha.trans_le hau) hu.le
  exact h y u ((Real.log_pos_iff hy.le).mp hlog).le hu hu₁ hau

theorem weightedMangoldt : PrimeCountsSpec.weightedMangoldtStatement :=
  Ordinary.weightedMangoldt

end OrdinaryV89.PrimeCounts

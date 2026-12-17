import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountingFunctions
import Mathlib.NumberTheory.ArithmeticFunction.Misc

open scoped BigOperators

namespace ArithmeticShiftLaws

abbrev omega := CountingFunctionsSpec.omega
abbrev bigOmega := CountingFunctionsSpec.bigOmega

noncomputable abbrev vonMangoldt (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n
noncomputable abbrev lambdaK := CountingFunctionsSpec.lambdaK

private theorem omega_eq_cardDistinctFactors (n : ℕ) :
    omega n = ArithmeticFunction.cardDistinctFactors n := by
  change n.primeFactors.card = ArithmeticFunction.cardDistinctFactors n
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← Nat.toFinset_factors, List.card_toFinset]

private theorem bigOmega_eq_cardFactors (n : ℕ) : bigOmega n = ArithmeticFunction.cardFactors n :=
  ArithmeticFunction.cardFactors_eq_sum_factorization.symm

theorem omega_additive : CoreSpec.IsAdditive omega := by
  intro m n _ _ h
  simpa only [omega_eq_cardDistinctFactors] using ArithmeticFunction.cardDistinctFactors_mul h

theorem bigOmega_mul (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    bigOmega (m * n) = bigOmega m + bigOmega n := by
  simpa only [bigOmega_eq_cardFactors] using ArithmeticFunction.cardFactors_mul hm.ne' hn.ne'

theorem omega_primePow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : omega (p ^ k) = 1 := by
  rw [omega_eq_cardDistinctFactors, ArithmeticFunction.cardDistinctFactors_apply_prime_pow hp hk.ne']

theorem bigOmega_primePow (p k : ℕ) (hp : p.Prime) : bigOmega (p ^ k) = k := by
  rw [bigOmega_eq_cardFactors, ArithmeticFunction.cardFactors_apply_prime_pow hp]

theorem omega_eq_one_iff (n : ℕ) (_hn : 0 < n) : omega n = 1 ↔ IsPrimePow n :=
  (isPrimePow_iff_card_primeFactors_eq_one (n := n)).symm

theorem bigOmega_eq_one_iff (n : ℕ) (_hn : 0 < n) : bigOmega n = 1 ↔ n.Prime := by
  rw [bigOmega_eq_cardFactors, ArithmeticFunction.cardFactors_eq_one_iff_prime]

theorem omega_sum_divisors (n : ℕ) (_hn : 0 < n) :
    (∑ d ∈ n.divisors, if d.Prime then (1 : ℕ) else 0) = omega n := by
  change (∑ d ∈ n.divisors, if d.Prime then (1 : ℕ) else 0) = n.primeFactors.card
  rw [← Finset.card_filter, Nat.primeFactors_eq_to_filter_divisors_prime]

theorem bigOmega_sum_divisors (n : ℕ) (_hn : 0 < n) :
    (∑ d ∈ n.divisors, if IsPrimePow d then (1 : ℕ) else 0) = bigOmega n := by
  clear _hn
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp [bigOmega_eq_cardFactors]
  | prime_pow p k hp =>
    rw [Nat.sum_divisors_prime_pow hp, Finset.sum_range_succ', pow_zero, bigOmega_primePow p k hp]
    simp [isPrimePow_pow_iff, hp.isPrimePow, not_isPrimePow_one]
  | coprime a b ha hb hab iha ihb =>
    simp only [← Finset.card_filter] at iha ihb ⊢
    rw [Nat.mul_divisors_filter_prime_pow hab, Finset.filter_union,
      Finset.card_union_of_disjoint (Nat.disjoint_divisors_filter_isPrimePow hab), iha, ihb,
      bigOmega_mul a b (Nat.zero_lt_one.trans ha) (Nat.zero_lt_one.trans hb)]

theorem vonMangoldt_primePow (p k : ℕ) (hp : p.Prime) (hk : 0 < k) :
    vonMangoldt (p ^ k) = Real.log (p : ℝ) :=
  (ArithmeticFunction.vonMangoldt_apply_pow hk.ne').trans
    (ArithmeticFunction.vonMangoldt_apply_prime hp)

theorem vonMangoldt_ne_zero_iff (n : ℕ) (_hn : 0 < n) :
    vonMangoldt n ≠ 0 ↔ IsPrimePow n :=
  ArithmeticFunction.vonMangoldt_ne_zero_iff

theorem vonMangoldt_sum_divisors (n : ℕ) (_hn : 0 < n) :
    (∑ d ∈ n.divisors, vonMangoldt d) = Real.log (n : ℝ) :=
  ArithmeticFunction.vonMangoldt_sum

end ArithmeticShiftLaws

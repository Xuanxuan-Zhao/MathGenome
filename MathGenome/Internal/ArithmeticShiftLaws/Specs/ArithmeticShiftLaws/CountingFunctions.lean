import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeParts
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

open scoped BigOperators

namespace ArithmeticShiftLaws.CountingFunctionsSpec

open CoreSpec

/-- The number of distinct prime divisors of a positive integer. -/
def omega (n : ℕ) : ℕ := n.primeFactors.card

/-- The number of prime factors counted with multiplicity. -/
def bigOmega (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, primeExponent p n

/-- The von Mangoldt function, with the real logarithm of the prime base at a prime power. -/
noncomputable def vonMangoldt (n : ℕ) : ℝ :=
  if IsPrimePow n then Real.log (n.minFac : ℝ) else 0

/-- The higher von Mangoldt function using pointwise logarithmic powers before convolution. -/
noncomputable def lambdaK (k : ℕ) : ℕ → ℂ :=
  dirichletConvolution moebius (fun n => (Real.log (n : ℝ) : ℂ) ^ k)

abbrev omegaType := type_of% @omega
abbrev bigOmegaType := type_of% @bigOmega
abbrev vonMangoldtType := type_of% @vonMangoldt
abbrev lambdaKType := type_of% @lambdaK

def omega_additiveStatement : Prop := IsAdditive omega

def bigOmega_mulStatement : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → bigOmega (m * n) = bigOmega m + bigOmega n

def omega_primePowStatement : Prop :=
  ∀ p k : ℕ, p.Prime → 0 < k → omega (p ^ k) = 1

def bigOmega_primePowStatement : Prop :=
  ∀ p k : ℕ, p.Prime → bigOmega (p ^ k) = k

def omega_eq_one_iffStatement : Prop :=
  ∀ n : ℕ, 0 < n → (omega n = 1 ↔ IsPrimePow n)

def bigOmega_eq_one_iffStatement : Prop :=
  ∀ n : ℕ, 0 < n → (bigOmega n = 1 ↔ n.Prime)

def omega_sum_divisorsStatement : Prop :=
  ∀ n : ℕ, 0 < n → (∑ d ∈ n.divisors, if d.Prime then (1 : ℕ) else 0) = omega n

def bigOmega_sum_divisorsStatement : Prop :=
  ∀ n : ℕ, 0 < n → (∑ d ∈ n.divisors, if IsPrimePow d then (1 : ℕ) else 0) = bigOmega n

def vonMangoldt_primePowStatement : Prop :=
  ∀ p k : ℕ, p.Prime → 0 < k → vonMangoldt (p ^ k) = Real.log (p : ℝ)

def vonMangoldt_ne_zero_iffStatement : Prop :=
  ∀ n : ℕ, 0 < n → (vonMangoldt n ≠ 0 ↔ IsPrimePow n)

def vonMangoldt_sum_divisorsStatement : Prop :=
  ∀ n : ℕ, 0 < n → (∑ d ∈ n.divisors, vonMangoldt d) = Real.log (n : ℝ)

end ArithmeticShiftLaws.CountingFunctionsSpec

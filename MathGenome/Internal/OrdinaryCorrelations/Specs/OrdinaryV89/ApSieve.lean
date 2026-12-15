import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCrt
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Data.Nat.Totient

open scoped BigOperators

namespace OrdinaryV89.ApSieveSpec

/-- Number of distinct prime divisors. -/
def omega (n : ℕ) : ℕ := n.primeFactors.card

/-- Number of prime divisors counted with multiplicity. -/
def bigOmega (n : ℕ) : ℕ := ArithmeticFunction.cardFactors n

noncomputable def vonMangoldt : ArithmeticFunction ℝ := ArithmeticFunction.vonMangoldt

def totient : ℕ → ℕ := Nat.totient

def omegaType := ℕ → ℕ
def bigOmegaType := ℕ → ℕ
def vonMangoldtType := ArithmeticFunction ℝ
def totientType := ℕ → ℕ

def moebiusPrimeProductStatement : Prop :=
  ∀ n : ℕ, 0 < n →
    (∑ d ∈ n.divisors, moebius d) = ∏ _p ∈ n.primeFactors, ((1 : ℂ) - 1)

def moebiusDivisorSumStatement : Prop :=
  ∀ n : ℕ, 0 < n → (∑ d ∈ n.divisors, moebius d) = if n = 1 then 1 else 0

/-- Every positive square divisor root of a positive `n` is a divisor of `n`. -/
def squareDivisors (n : ℕ) : Finset ℕ := n.divisors.filter fun d => d ^ 2 ∣ n

def moebiusSquareDivisorSumStatement : Prop :=
  ∀ n : ℕ, 0 < n →
    (∑ d ∈ squareDivisors n, moebius d) = if Squarefree n then 1 else 0

def moebiusLiouvilleStatement : Prop :=
  ∀ n : ℕ, 0 < n → moebius n = liouville n * ∑ d ∈ squareDivisors n, moebius d

/-- Positive multiples of `d` up to a cutoff containing the support. -/
def multiplesUpTo (N d : ℕ) : Finset ℕ := (Finset.Icc 1 N).filter fun b => d ∣ b

def upwardInversionStatement : Prop :=
  ∀ {R : Type*} [Ring R] (N : ℕ) (a A : ℕ → R),
    (∀ b > N, a b = 0) →
    (∀ d > 0, A d = ∑ b ∈ multiplesUpTo N d, a b) →
    ∀ d > 0, a d =
      ∑ b ∈ multiplesUpTo N d, (ArithmeticFunction.moebius (b / d) : R) * A b

def downwardInversionStatement : Prop :=
  ∀ {R : Type*} [Ring R] (a A : ℕ → R),
    (∀ n > 0, A n = ∑ d ∈ n.divisors, a d) →
    ∀ n > 0, a n =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : R) * A (n / d)

def moebiusConvolutionInverseStatement : Prop :=
  (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 ∧
    (ArithmeticFunction.zeta * ArithmeticFunction.moebius : ArithmeticFunction ℤ) = 1

def vonMangoldtValuesStatement : Prop :=
  (∀ p k : ℕ, p.Prime → 0 < k → vonMangoldt (p ^ k) = log p) ∧
    (∀ n : ℕ, 0 < n → ¬IsPrimePow n → vonMangoldt n = 0)

def logDivisorSumStatement : Prop :=
  ∀ n : ℕ, 0 < n → log n = ∑ d ∈ n.divisors, vonMangoldt d

def totientProductStatement : Prop :=
  ∀ q : ℕ, 0 < q → (totient q : ℚ) = q * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℚ))

def totientDivisorSumStatement : Prop :=
  ∀ q : ℕ, 0 < q → (∑ l ∈ q.divisors, totient l) = q

def totientCardUnitsStatement : Prop :=
  ∀ q : ℕ, 0 < q → Nat.card (ZMod q)ˣ = totient q

def totientPrimePowerCoordinatesStatement : Prop :=
  ∀ q : ℕ, 0 < q →
    let m := ApCrtSpec.primePowerModulus q
    (∃ e : (ZMod q)ˣ ≃* (∀ p : q.primeFactors, (ZMod (m p))ˣ),
      ∀ (u : (ZMod q)ˣ) p, (e u p : ZMod (m p)) = ((u : ZMod q).val : ZMod (m p))) ∧
    totient q = ∏ p : q.primeFactors, totient (m p)

end OrdinaryV89.ApSieveSpec

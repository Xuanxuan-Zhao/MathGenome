import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSieve
import Mathlib.Algebra.BigOperators.Finprod

open scoped BigOperators

namespace ShiftLimits.Classical.CrtSpec

def EuclideanStep : Prop :=
  ∀ a b : ℤ, 0 < b →
    let r := a - (a / b) * b
    (0 ≤ r ∧ r < b) ∧ ∀ d : ℤ, (d ∣ a) ∧ (d ∣ b) ↔ (d ∣ b) ∧ (d ∣ r)

def Bezout : Prop :=
  ∀ a b : ℤ, ∃ u v : ℤ, u * a + v * b = (a.gcd b : ℤ)

def CoprimeCancellation : Prop :=
  ∀ p a b : ℤ, p.gcd a = 1 → p ∣ a * b → p ∣ b

def PrimeFactorization : Prop :=
  ∀ n : ℕ, 0 < n →
    ∃! f : ℕ →₀ ℕ, (∀ p ∈ f.support, p.Prime) ∧ f.prod (· ^ ·) = n

def BezoutSolution : Prop :=
  ∀ a b u v x y : ℤ, u * a + v * b = 1 →
    ∀ z : ℤ, (z ≡ x [ZMOD a]) ∧ (z ≡ y [ZMOD b]) ↔
      z ≡ x * v * b + y * u * a [ZMOD a * b]

def CoprimePairSolution : Prop :=
  ∀ a b x y : ℤ, a.gcd b = 1 →
    ∃ u v : ℤ, u * a + v * b = 1 ∧
      ∀ z : ℤ, (z ≡ x [ZMOD a]) ∧ (z ≡ y [ZMOD b]) ↔
        z ≡ x * v * b + y * u * a [ZMOD a * b]

def FiniteCongruences : Prop :=
  ∀ {ι : Type*} (s : Finset ι) (m : ι → ℕ) (r : ι → ℤ),
    (∀ i ∈ s, 0 < m i) →
    ((∀ i ∈ s, ∀ j ∈ s, ((m i).gcd (m j) : ℤ) ∣ r i - r j) ↔
      ∃ x : ℤ, ∀ z : ℤ,
        (∀ i ∈ s, z ≡ r i [ZMOD (m i : ℤ)]) ↔
          z ≡ x [ZMOD ((s.lcm m : ℕ) : ℤ)])

open OrdinaryV89.ApCrtSpec (cofactorIdempotent primePowerModulus RectangleUniform)

noncomputable def CoprimeCoordinates : Prop := by
  classical
  exact ∀ {ι : Type*} [Fintype ι] (m : ι → ℕ), (∀ i, 0 < m i) →
    Pairwise (fun i j => (m i).Coprime (m j)) →
    let M := ∏ i, m i
    ∃ e : ZMod M ≃+* (∀ i, ZMod (m i)),
      (∀ (z : ℤ) i, e (z : ZMod M) i = (z : ZMod (m i))) ∧
      (∀ i, let q := M / m i
        (Nat.gcdA q (m i) : ZMod (m i)) = (q : ZMod (m i))⁻¹) ∧
      (∀ i j, e (cofactorIdempotent m i : ZMod M) j = if i = j then 1 else 0) ∧
      (∀ x, e.symm x = ∑ i, (x i).val * (cofactorIdempotent m i : ZMod M))

def CofactorIdempotent : Prop :=
  ∀ {ι : Type*} [Fintype ι] (m : ι → ℕ), (∀ i, 0 < m i) →
    Pairwise (fun i j => (m i).Coprime (m j)) →
    ∀ i : ι, let t := (cofactorIdempotent m i : ZMod (∏ j, m j))
    t * t = t

def PrimePowerUniform : Prop :=
  ∀ (n : ℕ) (hn : 0 < n),
    letI : NeZero n := ⟨hn.ne'⟩
    ∃ e : ZMod n ≃+* (∀ p : n.primeFactors, ZMod (primePowerModulus n p)),
      (∀ (z : ℤ) p, e (z : ZMod n) p = (z : ZMod (primePowerModulus n p))) ∧
      RectangleUniform (primePowerModulus n) e

def OmegaType := ℕ → ℕ
abbrev omega : ℕ → ℕ := fun n => n.primeFactors.card

def VonMangoldtType := ArithmeticFunction ℝ
noncomputable abbrev vonMangoldt : ArithmeticFunction ℝ :=
  ArithmeticFunction.vonMangoldt

def TotientType := ℕ → ℕ
abbrev totient : ℕ → ℕ := Nat.totient

open OrdinaryV89 (moebius liouville)
open OrdinaryV89.ApSieveSpec (squareDivisors multiplesUpTo)

def MoebiusPrimeProduct : Prop :=
  ∀ n : ℕ, 0 < n →
    (∑ d ∈ n.divisors, moebius d) = ∏ _p ∈ n.primeFactors, ((1 : ℂ) - 1)

def MoebiusDivisorSum : Prop :=
  ∀ n : ℕ, 0 < n → (∑ d ∈ n.divisors, moebius d) = if n = 1 then 1 else 0

def MemSquareDivisors : Prop :=
  ∀ n : ℕ, 0 < n → ∀ d : ℕ, d ∈ squareDivisors n ↔ d ^ 2 ∣ n

def MoebiusSquareDivisorSum : Prop :=
  ∀ n : ℕ, 0 < n →
    (∑ d ∈ squareDivisors n, moebius d) = if Squarefree n then 1 else 0

def MoebiusLiouville : Prop :=
  ∀ n : ℕ, 0 < n → moebius n = liouville n * ∑ d ∈ squareDivisors n, moebius d

def MoebiusSquarefreeIndicator : Prop :=
  ∀ n : ℕ, 0 < n → moebius n = liouville n * (if Squarefree n then 1 else 0)

def MoebiusConvolutionInverse : Prop :=
  (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 ∧
    (ArithmeticFunction.zeta * ArithmeticFunction.moebius : ArithmeticFunction ℤ) = 1

def DivisorInversion : Prop :=
  ∀ {R : Type*} [Ring R] (a A : ℕ → R),
    (∀ n > 0, A n = ∑ d ∈ n.divisors, a d) →
    ∀ n > 0, a n =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : R) * A (n / d)

def MultipleInversion : Prop :=
  ∀ {R : Type*} [Ring R] (N : ℕ) (a A : ℕ → R),
    (∀ b > N, a b = 0) →
    (∀ d > 0, A d = ∑ b ∈ multiplesUpTo N d, a b) →
    ∀ d > 0, a d =
      ∑ b ∈ multiplesUpTo N d, (ArithmeticFunction.moebius (b / d) : R) * A b

/-- Inversion over all positive multiples, given a finite set containing the support. -/
def FiniteSupportMultipleInversion : Prop :=
  ∀ {R : Type*} [Ring R] (s : Finset ℕ) (a A : ℕ → R),
    (∀ c > 0, c ∉ s → a c = 0) →
    (∀ d > 0, A d = ∑ c ∈ s.filter (fun c => 0 < c ∧ d ∣ c), a c) →
    ∀ d > 0, a d =
      ∑ᶠ b : ℕ, if 0 < b ∧ d ∣ b then (ArithmeticFunction.moebius (b / d) : R) * A b else 0

def VonMangoldtValues : Prop :=
  (∀ p k : ℕ, p.Prime → 0 < k → vonMangoldt (p ^ k) = Real.log p) ∧
    (∀ n : ℕ, 0 < n → ¬IsPrimePow n → vonMangoldt n = 0)

def VonMangoldtDivisorSum : Prop :=
  ∀ n : ℕ, 0 < n → (∑ d ∈ n.divisors, vonMangoldt d) = Real.log n

def TotientCardUnits : Prop :=
  ∀ q : ℕ, 0 < q → totient q = Nat.card (ZMod q)ˣ

def TotientProduct : Prop :=
  ∀ q : ℕ, 0 < q → (totient q : ℚ) = q * ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℚ))

end ShiftLimits.Classical.CrtSpec

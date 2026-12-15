import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace OrdinaryV89.ApCrtSpec

def EuclideanStep : Prop :=
  ∀ (a b : ℤ), 0 < b →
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

def FiniteCongruences : Prop :=
  ∀ {ι : Type*} (s : Finset ι) (m : ι → ℕ) (r : ι → ℤ),
    (∀ i ∈ s, 0 < m i) →
    ((∀ i ∈ s, ∀ j ∈ s, ((m i).gcd (m j) : ℤ) ∣ r i - r j) ↔
      ∃ x : ℤ, ∀ z : ℤ,
        (∀ i ∈ s, z ≡ r i [ZMOD (m i : ℤ)]) ↔
          z ≡ x [ZMOD ((s.lcm m : ℕ) : ℤ)])

/-- The integer lift of the cofactor times its inverse modulo the omitted factor. -/
def cofactorIdempotent {ι : Type*} [Fintype ι] (m : ι → ℕ) (i : ι) : ℤ :=
  let q := (∏ j, m j) / m i
  (q : ℤ) * Nat.gcdA q (m i)

noncomputable def CoprimeCoordinates : Prop := by
  classical
  exact
    ∀ {ι : Type*} [Fintype ι] (m : ι → ℕ), (∀ i, 0 < m i) →
      Pairwise (fun i j => (m i).Coprime (m j)) →
      let M := ∏ j, m j
      ∃ e : ZMod M ≃+* (∀ i, ZMod (m i)),
        (∀ (z : ℤ) i, e (z : ZMod M) i = (z : ZMod (m i))) ∧
        (∀ i, let q := M / m i
          (Nat.gcdA q (m i) : ZMod (m i)) = (q : ZMod (m i))⁻¹) ∧
        (∀ i j, e (cofactorIdempotent m i : ZMod M) j =
          if i = j then 1 else 0) ∧
        (∀ x, e.symm x = ∑ i, (x i).val * (cofactorIdempotent m i : ZMod M))

/-- Normalized counting probability of any rectangle equals the product of its
coordinate probabilities under the uniform laws. -/
noncomputable def RectangleUniform {ι : Type*} [Fintype ι] {M : ℕ} [NeZero M]
    (m : ι → ℕ) (reduce : ZMod M → ∀ i, ZMod (m i)) : Prop := by
  classical
  exact ∀ A : ∀ i, Finset (ZMod (m i)),
    ((Finset.univ.filter fun z => ∀ i, reduce z i ∈ A i).card : ℚ) / (M : ℚ) =
      ∏ i, ((A i).card : ℚ) / (m i : ℚ)

def primePowerModulus (n : ℕ) (p : n.primeFactors) : ℕ :=
  (p : ℕ) ^ n.factorization p

def PrimePowerUniform : Prop :=
  ∀ (n : ℕ) [NeZero n],
    ∃ e : ZMod n ≃+* (∀ p : n.primeFactors, ZMod (primePowerModulus n p)),
      (∀ (z : ℤ) p, e (z : ZMod n) p = (z : ZMod (primePowerModulus n p))) ∧
      RectangleUniform (primePowerModulus n) e

end OrdinaryV89.ApCrtSpec

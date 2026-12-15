import Mathlib.FieldTheory.Finite.GaloisField

open Polynomial
open scoped Polynomial BigOperators

namespace Specs.OrdinaryV89.ApFrobenius

universe u

/-- The iterates indexed below the degree enumerate the orbit without repetition,
and the corresponding monic linear factors multiply to the original polynomial. -/
def FrobeniusFactorization : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {L : Type u} [Field L] [Algebra (ZMod p) L]
    (P : (ZMod p)[X]) (α : L), P.Monic → Irreducible P → aeval α P = 0 →
    let conjugate : Fin P.natDegree → L := fun i => α ^ (p ^ i.val)
    Function.Injective conjugate ∧
      Set.range conjugate = Set.range (fun i : ℕ => α ^ (p ^ i)) ∧
      P.map (algebraMap (ZMod p) L) = ∏ i, (X - C (conjugate i))

/-- A root is fixed by exactly the iterates indexed by multiples of the degree. -/
def FrobeniusPeriod : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {L : Type u} [Field L] [Algebra (ZMod p) L]
    (P : (ZMod p)[X]) (α : L), Irreducible P → aeval α P = 0 →
    ∀ n : ℕ, α ^ (p ^ n) = α ↔ P.natDegree ∣ n

/-- Both formulas for the norm after embedding the prime field into the extension. -/
def FiniteFieldNorm : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime], n ≠ 0 → ∀ x : GaloisField p n,
    algebraMap (ZMod p) (GaloisField p n) (Algebra.norm (ZMod p) x) =
        ∏ i ∈ Finset.range n, x ^ (p ^ i) ∧
      (∏ i ∈ Finset.range n, x ^ (p ^ i)) = x ^ ((p ^ n - 1) / (p - 1))

end Specs.OrdinaryV89.ApFrobenius

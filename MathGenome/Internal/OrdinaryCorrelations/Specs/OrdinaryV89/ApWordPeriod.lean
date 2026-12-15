import Mathlib.Algebra.Ring.Periodic
import Mathlib.RingTheory.Binomial
import Mathlib.SetTheory.Cardinal.Finite

namespace OrdinaryV89.Specs.ApWordPeriod

/-- The positive-degree binomial coefficients of the shift are divisible by the group order. -/
def cardDvdChoose : Prop :=
  ∀ {G : Type*} [Group G] [Finite G] (k j : ℕ), 0 < j → j ≤ k →
    Nat.card G ∣ Nat.choose (k.factorial * Nat.card G) j

/-- The negative-argument formula for the integer binomial coefficient. -/
def chooseNeg : Prop :=
  ∀ (a j : ℕ), 0 < a →
    Ring.choose (-(a : ℤ)) j = (-1 : ℤ) ^ j * (Nat.choose (a + j - 1) j : ℤ)

/-- Translation by the shift preserves the binomial exponent modulo the group order. -/
def chooseModEq : Prop :=
  ∀ {G : Type*} [Group G] [Finite G] (k j : ℕ) (n : ℤ), 0 < j → j ≤ k →
    Ring.choose ((↑(k.factorial * Nat.card G) : ℤ) + n) j ≡
      Ring.choose n j [ZMOD (Nat.card G : ℤ)]

/-- The list product takes the factors in increasing index order from zero through k. -/
def wordPeriodic : Prop :=
  ∀ {G : Type*} [Group G] [Finite G] (k : ℕ) (c : Fin (k + 1) → G),
    Function.Periodic (fun n : ℤ => (List.ofFn fun j => c j ^ Ring.choose n j.val).prod)
      (↑(k.factorial * Nat.card G) : ℤ)

end OrdinaryV89.Specs.ApWordPeriod

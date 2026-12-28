import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.Peano
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.Lattice
import Mathlib.Logic.Equiv.Defs

namespace Specs.JointFoundations.FND01

universe u

/-- Arithmetic on every Peano system, including comparison with natural arithmetic
and uniqueness among arbitrary binary operations satisfying the recursions. -/
def peanoArithmetic : Prop :=
  ∀ (P : Type u) (z : P) (s : P → P), Peano P z s →
    ∃ (R : CommSemiring P) (O : LinearOrder P) (e : ℕ ≃ P),
      letI := R
      letI := O
      e 0 = z ∧ (∀ n, e (n + 1) = s (e n)) ∧
      (0 : P) = z ∧ (1 : P) = s z ∧
      (∀ m n, e (m + n) = e m + e n) ∧
      (∀ m n, e (m * n) = e m * e n) ∧
      (∀ m n, e m ≤ e n ↔ m ≤ n) ∧
      (∀ a : P, a + z = a) ∧
      (∀ a b : P, a + s b = s (a + b)) ∧
      (∀ a : P, a * z = z) ∧
      (∀ a b : P, a * s b = a * b + a) ∧
      (∀ f : P → P → P, (∀ a, f a z = a) →
        (∀ a b, f a (s b) = s (f a b)) → f = (· + ·)) ∧
      (∀ g : P → P → P, (∀ a, g a z = z) →
        (∀ a b, g a (s b) = g a b + a) → g = (· * ·)) ∧
      (∀ a b c : P, a + c = b + c → a = b) ∧
      (∀ a b : P, a ≤ b ↔ ∃ c, b = a + c) ∧
      (∀ a b c : P, a ≤ b → a + c ≤ b + c) ∧
      (∀ a b c : P, c ≠ z → a < b → a * c < b * c)

end Specs.JointFoundations.FND01

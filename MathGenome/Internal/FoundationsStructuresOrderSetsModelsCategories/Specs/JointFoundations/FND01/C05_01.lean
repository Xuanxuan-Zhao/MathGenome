import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.InductiveSet
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.PeanoArithmetic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs

namespace Specs.JointFoundations.FND01

universe u v

def orderedArithmetic : Prop :=
  ∀ (P : Type u) (z : P) (s : P → P), Peano P z s →
    ∃ (R : CommSemiring P) (O : LinearOrder P) (e : ℕ ≃ P),
      letI := R
      letI := O
      e 0 = z ∧ (∀ n, e (n + 1) = s (e n)) ∧
      (0 : P) = z ∧ (1 : P) = s z ∧
      (∀ a : P, a + z = a) ∧
      (∀ a b : P, a + s b = s (a + b)) ∧
      (∀ a : P, a * z = z) ∧
      (∀ a b : P, a * s b = a * b + a) ∧
      (∀ a b c : P, a + c = b + c → a = b) ∧
      (∀ a b : P, a ≤ b ↔ ∃ c, b = a + c) ∧
      (∀ m n, e m ≤ e n ↔ m ≤ n) ∧
      (∀ (A : Type v) [CommSemiring A], ∃ f : P →+* A,
        (∀ n, f (e n) = n • (1 : A)) ∧ ∀ g : P →+* A, g = f) ∧
      (∀ (K : Type v) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
        ∀ f : P →+* K, StrictMono f ∧ ∀ a b, f a ≤ f b ↔ a ≤ b)

def countingAgreement : Prop :=
  ∀ I : ZFSet.{u}, Counting.inductiveSet I →
    let P := {x : ZFSet // x ∈ Counting.least I}
    ∃ (z : P) (s : P → P),
      z.val = ∅ ∧ (∀ x, (s x).val = Counting.succ x.val) ∧ Peano P z s ∧
      ∀ (O : LinearOrder P) (e : ℕ ≃ P),
        e 0 = z → (∀ n, e (n + 1) = s (e n)) →
        (∀ m n, O.le (e m) (e n) ↔ m ≤ n) →
        ∀ a b : P, O.lt a b ↔ a.val ∈ b.val

end Specs.JointFoundations.FND01

import Mathlib.Basic.ExistsUnique

namespace Specs.JointFoundations.FND01

universe u

def indexedPrimitiveRecursion : Prop :=
  ∀ (B : Nat → Type u) (b : B 0) (h : ∀ n, B n → B (n + 1)),
    ∃! f : (n : Nat) → B n, f 0 = b ∧ ∀ n, f (n + 1) = h n (f n)

def fixedPrimitiveRecursion : Prop :=
  ∀ (A : Type u) (b : A) (h : Nat → A → A),
    ∃! f : Nat → A, f 0 = b ∧ ∀ n, f (n + 1) = h n (f n)

end Specs.JointFoundations.FND01

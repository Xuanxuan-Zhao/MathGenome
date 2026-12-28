import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Order.Bounds.Defs

universe u

namespace JointFoundations.FND01

/-- The least-upper-bound property of C05 and D02. -/
def HasSuprema (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] : Prop :=
  ∀ S : Set F, S.Nonempty → BddAbove S → ∃ x : F, IsLUB S x

/-- The natural numbers are unbounded above in the field. -/
def NaturalsUnbounded (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] : Prop :=
  ∀ x : F, ∃ n : ℕ, x < (n : F)

/-- D02 Cauchy condition with a common threshold for both indices. -/
def FieldCauchy {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x : ℕ → F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → |x n - x m| < ε

/-- D02 convergence in the order of the field. -/
def FieldConverges {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x : ℕ → F) (a : F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |x n - a| < ε

namespace Specs

def fieldPredicateType :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F], Prop

def sequencePredicateType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F], (ℕ → F) → Prop

def convergenceType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F], (ℕ → F) → F → Prop

end Specs
end JointFoundations.FND01

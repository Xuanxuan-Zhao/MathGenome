import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.OrderedField
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.C05_03
import Mathlib.Algebra.Order.Archimedean.Real.Basic

open JointFoundations.FND01
open JointFoundations.FND01.C05_03
open JointFoundations.FND01.IntegerPairs

namespace Specs.JointFoundations.FND01.C05_04

universe u

def infima : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    HasSuprema F → ∀ S : Set F, S.Nonempty → BddBelow S → ∃ a, IsGLB S a

def naturalsUnbounded : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    HasSuprema F → NaturalsUnbounded F

def reciprocals : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    HasSuprema F → ∀ ε : F, 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < 1 / (n : F) ∧ 1 / (n : F) < ε

def densityOfUnbounded : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    NaturalsUnbounded F → ∀ {x y : F}, x < y → ∃ q : ℚ, x < (q : F) ∧ (q : F) < y

def density : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    HasSuprema F → ∀ {x y : F}, x < y → ∃ q : ℚ, x < (q : F) ∧ (q : F) < y

def fractionEmbedding : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    ∃ e : Q ≃ ℚ,
      letI : Field Q := e.field
      letI : LinearOrder Q := LinearOrder.lift' e e.injective
      let i : Z →+* Q := (Int.castRingHom Q).comp ringEquivInt.toRingHom
      (∀ a b, e (frac a b) = (a : ℚ) / b.val) ∧
      ∃ f : Q →+* F, StrictMono f ∧
        (∀ q, f q = (e q : F)) ∧ (∀ n, f (i (j n)) = (n : F)) ∧
        (NaturalsUnbounded F → ∀ {x y : F}, x < y → ∃ q : Q, x < f q ∧ f q < y)

def realHasSuprema : Prop := HasSuprema ℝ

end Specs.JointFoundations.FND01.C05_04

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.IntegerPairs
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.PositiveFractions
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Data.Rat.Cast.Order

open JointFoundations.FND07.PositiveFractions
open JointFoundations.FND01.IntegerPairs

namespace JointFoundations.FND01.C05_03

def Q := Quotient (JointFoundations.FND07.PositiveFractions.balance ℤ)

def frac (a : ℤ) (b : {z : ℤ // 0 < z}) : Q :=
  Quotient.mk (JointFoundations.FND07.PositiveFractions.balance ℤ) (a, b)

end JointFoundations.FND01.C05_03

open JointFoundations.FND01.C05_03
namespace Specs.JointFoundations.FND01.C05_03

universe u

def frac_eq_iff : Prop := ∀ a b c d, frac a b = frac c d ↔ a * d.val = b.val * c

def rational_model : Prop :=
  ∃ e : Q ≃ ℚ,
    letI : Field Q := e.field
    letI : LinearOrder Q := LinearOrder.lift' e e.injective
    let i : Z →+* Q := (Int.castRingHom Q).comp ringEquivInt.toRingHom
    IsStrictOrderedRing Q ∧
    (∀ a b, e (frac a b) = (a : ℚ) / b.val) ∧
    (∀ a b c d, frac a b + frac c d =
      frac (a * d.val + b.val * c) ⟨b.val * d.val, mul_pos b.property d.property⟩) ∧
    (∀ a b c d, frac a b * frac c d =
      frac (a * c) ⟨b.val * d.val, mul_pos b.property d.property⟩) ∧
    (∀ a b c d, frac a b < frac c d ↔ a * d.val < b.val * c) ∧
    frac 0 ⟨1, one_pos⟩ = 0 ∧ frac 1 ⟨1, one_pos⟩ = 1 ∧
    (∀ a b, -frac a b = frac (-a) b) ∧
    (∀ a b (h : 0 < a), (frac a b)⁻¹ = frac b.val ⟨a, h⟩) ∧
    (∀ a b (h : a < 0), (frac a b)⁻¹ = frac (-b.val) ⟨-a, neg_pos.mpr h⟩) ∧
    (∀ n, j n = pair n 0) ∧ StrictMono j ∧
    (∀ z, i z = frac (ringEquivInt z) ⟨1, one_pos⟩) ∧ StrictMono i ∧
    ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
      ∃ f : Q →+* F, StrictMono f ∧
        (∀ a b, f (frac a b) = (a : F) / b.val) ∧
        (∀ g : Q →+* F, g = f)

end Specs.JointFoundations.FND01.C05_03

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.PairField
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.FieldRoots
import Mathlib.Analysis.Complex.Norm
import Mathlib.LinearAlgebra.Complex.Module

universe u
namespace JointFoundations.FND01

noncomputable def Pair.modulus {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (z : Pair F) : F := fieldSqrt (z.re ^ 2 + z.im ^ 2)

namespace C05_05Specs
open Pair

def modulusType := ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F], Pair F → F

def algebraic : Prop :=
  PairSpecs.operations.{u} ∧ PairSpecs.embedding.{u} ∧ PairSpecs.i_sq.{u} ∧
  PairSpecs.decomposition.{u} ∧ PairSpecs.conjugation.{u} ∧ PairSpecs.mul_conj.{u} ∧
  PairSpecs.no_order.{u}

def laws : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F], HasSuprema F →
    ∀ z w : Pair F, (0 ≤ modulus z ∧ modulus z ^ 2 = z.re ^ 2 + z.im ^ 2) ∧
      modulus (z * w) = modulus z * modulus w ∧
      modulus (z + w) ≤ modulus z + modulus w

def realModel : Prop :=
  ∃ e : Pair ℝ ≃ₐ[ℝ] ℂ, ∀ z : Pair ℝ,
    (e z).re = z.re ∧ (e z).im = z.im ∧
    e (conj ℝ z) = star (e z) ∧ modulus z = ‖e z‖

end C05_05Specs
end JointFoundations.FND01

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.OrderedField
import Mathlib.Algebra.QuadraticAlgebra.Basic

universe u

namespace JointFoundations.FND01

/-- The two coordinates are stored separately, with generator satisfying X² = -1. -/
abbrev Pair (F : Type u) [Field F] := QuadraticAlgebra F (-1) 0

namespace Pair

variable (F : Type u) [Field F]

def coords : Pair F ≃ F × F := QuadraticAlgebra.equivProd (-1) 0

def i : Pair F := ⟨0, 1⟩

def conj : Pair F ≃ₐ[F] Pair F where
  toFun := star
  invFun := star
  left_inv := star_involutive
  right_inv := star_involutive
  map_add' := star_add
  map_mul' x y := (star_mul x y).trans (mul_comm _ _)
  commutes' x := by apply QuadraticAlgebra.ext <;> simp

instance field [LinearOrder F] [IsStrictOrderedRing F] : Field (Pair F) := by
  letI : Fact (∀ r : F, r ^ 2 ≠ -1 + 0 * r) :=
    ⟨fun r => ne_of_gt (lt_of_lt_of_le (by simp) (sq_nonneg r))⟩
  exact inferInstanceAs (Field (QuadraticAlgebra F (-1) 0))

end Pair

namespace PairSpecs

def carrierType := ∀ (F : Type u) [Field F], Type u
def coordsType := ∀ (F : Type u) [Field F], Pair F ≃ F × F
def iType := ∀ (F : Type u) [Field F], Pair F
def conjType := ∀ (F : Type u) [Field F], Pair F ≃ₐ[F] Pair F
def fieldType := ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
  Field (Pair F)
def algebraType := ∀ (F : Type u) [Field F], Algebra F (Pair F)
abbrev algebra (F : Type u) [Field F] : Algebra F (Pair F) := inferInstance

open Pair

def operations : Prop :=
  ∀ (F : Type u) [Field F],
    coords F 0 = (0, 0) ∧ coords F 1 = (1, 0) ∧ coords F (i F) = (0, 1) ∧
    ∀ z w : Pair F, coords F z = (z.re, z.im) ∧
      coords F (z + w) = (z.re + w.re, z.im + w.im) ∧
      coords F (z * w) = (z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re)

def embedding : Prop :=
  ∀ (F : Type u) [Field F], Function.Injective (algebraMap F (Pair F)) ∧
    ∀ a : F, coords F (algebraMap F (Pair F) a) = (a, 0)

def i_sq : Prop := ∀ (F : Type u) [Field F], i F ^ 2 = -1

def decomposition : Prop :=
  ∀ (F : Type u) [Field F] (z : Pair F), ∃! p : F × F,
    z = algebraMap F (Pair F) p.1 + algebraMap F (Pair F) p.2 * i F

def conjugation : Prop :=
  ∀ (F : Type u) [Field F], Function.Involutive (conj F) ∧
    ∀ z : Pair F, coords F (conj F z) = (z.re, -z.im)

def mul_conj : Prop :=
  ∀ (F : Type u) [Field F] (z : Pair F),
    z * conj F z = algebraMap F (Pair F) (z.re ^ 2 + z.im ^ 2)

def positive : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (z : Pair F),
    z ≠ 0 → 0 < z.re ^ 2 + z.im ^ 2

def inverse : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] (z : Pair F),
    z ≠ 0 → z⁻¹ = conj F z / algebraMap F (Pair F) (z.re ^ 2 + z.im ^ 2)

def no_order : Prop :=
  ∀ (F : Type u) [Field F] [_o : LinearOrder (Pair F)], ¬ IsStrictOrderedRing (Pair F)

end PairSpecs
end JointFoundations.FND01

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.OrderedField

universe u
namespace JointFoundations.FND01

/-- The nonnegative square root when it exists, extended by zero elsewhere. -/
noncomputable def fieldSqrt {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (x : F) : F := by
  classical
  exact if h : ∃ y : F, 0 ≤ y ∧ y ^ 2 = x then h.choose else 0

namespace Specs

def fieldSqrtType :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F], F → F

def existsUniqueRoot : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    HasSuprema F → ∀ x : F, 0 ≤ x → ∃! y : F, 0 ≤ y ∧ y ^ 2 = x

def fieldSqrtSpec : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    HasSuprema F → ∀ x : F, 0 ≤ x → 0 ≤ fieldSqrt x ∧ fieldSqrt x ^ 2 = x

def fieldSqrtZero : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    HasSuprema F → fieldSqrt (0 : F) = 0

end Specs
end JointFoundations.FND01

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.CutData

universe u

namespace JointFoundations.FND01.Specs

def lowerCut_isRatCut : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    NaturalsUnbounded F → ∀ x : F, IsRatCut (lowerCut x)

def lowerCut_subset_iff : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    NaturalsUnbounded F → ∀ x y : F, lowerCut x ⊆ lowerCut y ↔ x ≤ y

def lowerCut_inverse : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    HasSuprema F → ∀ A : D, ∃ x : F, lowerCut x = A.val ∧
      IsLUB ((fun q : ℚ => (q : F)) '' A.val) x ∧
      ∀ y : F, lowerCut y = A.val → y = x

def lowerCut_rat : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    ∀ r : ℚ, lowerCut (r : F) = ratCut r

def lowerCut_zero : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    lowerCut (0 : F) = cutZero

def lowerCut_one : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    lowerCut (1 : F) = cutOne

end JointFoundations.FND01.Specs

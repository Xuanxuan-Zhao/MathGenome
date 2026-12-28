import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.CutData

universe u

namespace JointFoundations.FND01.Specs

def lowerCut_mul_nonneg : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    NaturalsUnbounded F → ∀ {x y : F}, 0 ≤ x → 0 ≤ y →
      lowerCut (x * y) = cutMulNonneg (lowerCut x) (lowerCut y)

def lowerCut_one_div_pos : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    NaturalsUnbounded F → ∀ {x : F}, 0 < x →
      lowerCut (1 / x) = cutInvPos (lowerCut x)

end JointFoundations.FND01.Specs

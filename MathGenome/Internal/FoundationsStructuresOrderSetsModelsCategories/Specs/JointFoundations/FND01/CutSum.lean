import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.CutData

universe u

namespace JointFoundations.FND01.Specs

def lowerCut_add : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    NaturalsUnbounded F → ∀ x y : F,
      lowerCut (x + y) = cutAdd (lowerCut x) (lowerCut y)

def lowerCut_neg : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    NaturalsUnbounded F → ∀ x : F, lowerCut (-x) = cutNeg (lowerCut x)

end JointFoundations.FND01.Specs

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.OrderedField

universe u

namespace JointFoundations.FND01.Specs

def rationalDensity : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    NaturalsUnbounded F → ∀ {x y : F}, x < y → ∃ q : ℚ, x < (q : F) ∧ (q : F) < y

def eventualReciprocals : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    NaturalsUnbounded F → ∀ ε : F, 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < 1 / (n : F) ∧ 1 / (n : F) < ε

end JointFoundations.FND01.Specs

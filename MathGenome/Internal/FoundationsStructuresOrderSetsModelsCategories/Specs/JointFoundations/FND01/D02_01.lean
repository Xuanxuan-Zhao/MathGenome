import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.OrderedField

universe u

namespace JointFoundations.FND01.Specs

/-- FND01-D02-01, Cauchy and least-upper-bound completeness. -/
def cauchyCompleteIffHasSuprema : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    NaturalsUnbounded F →
    ((∀ x : ℕ → F, FieldCauchy x → ∃ a : F, FieldConverges x a) ↔ HasSuprema F)

end JointFoundations.FND01.Specs

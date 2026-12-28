import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.OrderedField

universe u

namespace JointFoundations.FND01.Specs

/-- FND01-D02-01, from least upper bounds to sequential completeness. -/
def cauchyConvergenceOfSuprema : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    NaturalsUnbounded F → HasSuprema F →
    ∀ x : ℕ → F, FieldCauchy x → ∃ a : F, FieldConverges x a

end JointFoundations.FND01.Specs

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.D02_02

namespace JointFoundations.FND01.D02_03.Specs

/-- As in D02-02, ℝ is the quotient of rational Cauchy sequences. -/
def cauchy_complete : Prop :=
  ∀ x : ℕ → ℝ, FieldCauchy x → ∃ a : ℝ, FieldConverges x a

def has_suprema : Prop := HasSuprema ℝ

end JointFoundations.FND01.D02_03.Specs

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.CutData

namespace JointFoundations.FND01.Specs

def cutInclusionLinear : Prop := IsLinearOrder D cutLE

/-- The inherited subtype order on D is inclusion. -/
def cutUnionLUB : Prop :=
  ∀ S : Set D, S.Nonempty → BddAbove S →
    ∃ U : D, U.val = {q : ℚ | ∃ A ∈ S, q ∈ A.val} ∧ IsLUB S U

end JointFoundations.FND01.Specs

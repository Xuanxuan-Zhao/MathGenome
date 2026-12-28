import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Coarsening

namespace JointFoundations.FND03.Valued.Laws
universe u

def tame_composite : Prop :=
  ∀ {K : Type u} [Field K] {A W : ValuationSubring K} {U : ValuationSubring (Residue W)},
    Composite A W U → Tame A → Tame W ∧ Tame U

end JointFoundations.FND03.Valued.Laws

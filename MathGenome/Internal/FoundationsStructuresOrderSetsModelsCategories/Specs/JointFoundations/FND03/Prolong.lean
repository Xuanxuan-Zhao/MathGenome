import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Values

namespace JointFoundations.FND03.Valued.Laws

universe u v

def exists_extension : Prop :=
  ∀ {K : Type u} [Field K] {E : Type v} [Field E]
    (A : ValuationSubring K) (f : K →+* E),
    ∃ B : ValuationSubring E, Extends A B f

end JointFoundations.FND03.Valued.Laws

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Coordinates

namespace JointFoundations.FND03.Valued.Laws
universe u v

def coordinateMaximal : Prop :=
  ∀ {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {A : ValuationSubring K} {B : ValuationSubring F}
    (i : IsValuedEmbedding A B (algebraMap K F)) (p : ℕ) (t : F),
    ValueCoordinate i p t ∨ ResidueCoordinate i p t → AlgebraicallyMaximal B

end JointFoundations.FND03.Valued.Laws

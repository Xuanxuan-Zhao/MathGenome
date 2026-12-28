import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.KummerReduce
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CyclicForms

namespace JointFoundations.FND03.Valued
universe u v w

def Laws.mixedCoordinate : Prop :=
  ∀ {K : Type u} [Field K] {F : Type v} [Field F] [CharZero F] [Algebra K F]
    {A : ValuationSubring K} {B : ValuationSubring F}
    (i : IsValuedEmbedding A B (algebraMap K F)) (p : ℕ) (t : F),
    ValueCoordinate i p t ∨ ResidueCoordinate i p t →
    ∀ {L : Type w} [Field L] [Algebra F L] {D : ValuationSubring L}
      (j : IsValuedEmbedding B D (algebraMap F L))
      [FiniteDimensional F L] [IsGalois F L] [IsCyclic Gal(L/F)],
      Module.finrank F L = p → ramificationIndex j = p ∨ residueDegree j = p

end JointFoundations.FND03.Valued

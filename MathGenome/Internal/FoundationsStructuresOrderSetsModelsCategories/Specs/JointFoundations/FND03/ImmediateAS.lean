import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Slope
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CyclicForms

namespace JointFoundations.FND03.Valued.Laws
open IntermediateField RankOne Module
universe u

def immediateAS : Prop :=
  ∀ {K F L : Type u} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
    {A : ValuationSubring K} {B : ValuationSubring F} {V : ValuationSubring L},
    IsRankOne (Gamma A) → ∀ x : F, Transcendental K x →
    ImmediateIntermediate A B K⟮x⟯ → GeneratedHensel B K x →
    IsValuedEmbedding B V (algebraMap F L) →
    ∀ [FiniteDimensional F L] [IsGalois F L] [IsCyclic Gal(L/F)],
    finrank F L = p → ∃ z : L, GeneratedHensel V K z

end JointFoundations.FND03.Valued.Laws

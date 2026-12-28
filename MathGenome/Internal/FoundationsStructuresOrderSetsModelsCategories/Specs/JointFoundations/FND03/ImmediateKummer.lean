import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.KummerPolynomial
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CyclicForms

namespace JointFoundations.FND03.Valued
open IntermediateField RankOne Module
universe u

def Laws.immediateKummer : Prop :=
  ∀ {K F L : Type u} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
    [IsAlgClosed K] [CharZero K]
    {A : ValuationSubring K} {B : ValuationSubring F} {V : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K F) →
    IsValuedEmbedding B V (algebraMap F L) → IsRankOne (Gamma A) →
    ∀ (p : ℕ), p.Prime → ∀ [CharP (Residue A) p],
    ∀ x : F, Transcendental K x → ImmediateIntermediate A B K⟮x⟯ →
    GeneratedHensel B K x →
    ∀ [FiniteDimensional F L] [IsGalois F L] [IsCyclic Gal(L/F)],
    finrank F L = p → ∃ z : L, Transcendental K z ∧ GeneratedHensel V K z

end JointFoundations.FND03.Valued

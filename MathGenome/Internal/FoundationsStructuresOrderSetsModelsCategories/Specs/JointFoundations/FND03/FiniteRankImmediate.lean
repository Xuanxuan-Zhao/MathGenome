import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RankDrop

namespace JointFoundations.FND03.Valued.Laws
open RankOne IntermediateField
universe u

def finiteRankImmediate : Prop :=
  ∀ {K H M : Type u} [Field K] [Field H] [Field M]
    [Algebra K H] [Algebra H M] [Algebra K M] [IsScalarTower K H M]
    {A : ValuationSubring K} {B : ValuationSubring H} {V : ValuationSubring M}
    (h : IsValuedEmbedding A B (algebraMap K H)),
    Tame A → valuationRank A < ⊤ → ∀ p : ℕ, p.Prime → CharP (Residue A) p →
    Immediate h → ValuedFunctionField h → Algebra.trdeg K H = 1 →
    IsHenselization.{u,u,u} B V →
    ∃ y : M, Transcendental K y ∧ GeneratedHensel V K y

end JointFoundations.FND03.Valued.Laws

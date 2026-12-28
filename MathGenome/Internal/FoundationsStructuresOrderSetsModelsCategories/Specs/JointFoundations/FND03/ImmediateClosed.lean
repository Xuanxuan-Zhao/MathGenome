import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImmediateAS
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.WildTower

namespace JointFoundations.FND03.Valued.Laws
open RankOne
universe u

def immediateClosed : Prop :=
  ∀ {K H M : Type u} [Field K] [Field H] [Field M]
    [Algebra K H] [Algebra H M] [Algebra K M] [IsScalarTower K H M]
    [IsAlgClosed K] {A : ValuationSubring K} {B : ValuationSubring H}
    {V : ValuationSubring M} (h : IsValuedEmbedding A B (algebraMap K H)),
    IsRankOne (Gamma A) → ∀ p : ℕ, p.Prime → CharP (Residue A) p →
    Immediate h → ValuedFunctionField h → Algebra.trdeg K H = 1 →
    IsHenselization.{u,u,u} B V →
    ∃ z : M, Transcendental K z ∧ GeneratedHensel V K z

end JointFoundations.FND03.Valued.Laws

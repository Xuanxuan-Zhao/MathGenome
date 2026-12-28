import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TraceDescent
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CoarseTame
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.NoDefect

namespace JointFoundations.FND03.Valued.Laws
open RankOne
universe u

def rankZero : Prop :=
  ∀ {K H : Type u} [Field K] [Field H] [Algebra K H]
    {A : ValuationSubring K} {B : ValuationSubring H}
    (h : IsValuedEmbedding A B (algebraMap K H)),
    valuationRank A = 0 → Immediate h → Function.Surjective (algebraMap K H)

/-- The two adjacent stages are w and w followed by the rank-one s.
The induced valuation on Kw is s composed with the remaining valuation. -/
def rankDrop : Prop :=
  ∀ {K H : Type u} [Field K] [Field H] [Algebra K H]
    {A : ValuationSubring K} {B : ValuationSubring H}
    (h : IsValuedEmbedding A B (algebraMap K H)),
    Tame A → valuationRank A < ⊤ → ∀ p : ℕ, p.Prime → CharP (Residue A) p →
    Immediate h → ValuedFunctionField h → Algebra.trdeg K H = 1 →
    ∃ (W : ValuationSubring K) (U : ValuationSubring (Residue W))
      (w : Stages W U (algebraMap K H)),
      Composite A W U ∧ Composite B w.coarse w.induced ∧
      Function.Surjective (valueMap w.first) ∧ Tame U ∧
      letI := (residueMap w.first).toAlgebra
      ∃ (S : ValuationSubring (Residue W)) (D : ValuationSubring (Residue S))
        (s : Stages S D (residueMap w.first)),
        Composite U S D ∧ Composite w.induced s.coarse s.induced ∧
        Tame S ∧ IsRankOne (Gamma S) ∧ IsRankOne (Gamma s.coarse) ∧
        Immediate s.first ∧ ValuedFunctionField s.first ∧
        Algebra.trdeg (Residue W) (Residue w.coarse) = 1 ∧
        ∀ {M : Type u} [Field M] [Algebra (Residue w.coarse) M] [Algebra (Residue W) M]
          [IsScalarTower (Residue W) (Residue w.coarse) M] {V : ValuationSubring M},
          IsHenselization.{u,u,u} s.coarse V →
          ∃ x : M, Transcendental (Residue W) x ∧ GeneratedHensel V (Residue W) x

end JointFoundations.FND03.Valued.Laws

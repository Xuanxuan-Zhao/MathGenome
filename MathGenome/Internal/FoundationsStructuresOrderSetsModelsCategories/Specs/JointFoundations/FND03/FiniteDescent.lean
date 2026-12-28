import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImmediateClosed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TamePerfect
import Mathlib.FieldTheory.Galois.Basic

namespace JointFoundations.FND03.Valued.Laws
open RankOne IntermediateField
universe u

def completionGenerator : Prop :=
  ∀ {K H M : Type u} [Field K] [Field H] [Field M]
    [Algebra K H] [Algebra H M] [Algebra K M] [IsScalarTower K H M]
    {A : ValuationSubring K} {B : ValuationSubring H} {V : ValuationSubring M}
    (h : IsValuedEmbedding A B (algebraMap K H)),
    Tame A → IsRankOne (Gamma A) → Immediate h → ValuedFunctionField h →
    Algebra.trdeg K H = 1 → IsHenselization.{u,u,u} B V →
    (∀ b : H, ¬ OutsideCompletion B K b) →
    ∃ t : H, Transcendental K t ∧ FiniteDimensional K⟮t⟯ H ∧ Algebra.IsSeparable K⟮t⟯ H ∧
      GeneratedHensel V K (algebraMap H M t)

def finiteConstants : Prop :=
  ∀ {K M L N : Type u} [Field K] [Field M] [Field L] [Field N]
    [Algebra K M] [Algebra K L] [Algebra M N] [Algebra L N] [Algebra K N]
    [IsScalarTower K M N] [IsScalarTower K L N]
    {A : ValuationSubring K} {V : ValuationSubring M} {D : ValuationSubring L}
    {W : ValuationSubring N} (h : IsValuedEmbedding A V (algebraMap K M))
    (j : IsValuedEmbedding V W (algebraMap M N))
    (k : IsValuedEmbedding D W (algebraMap L N)),
    Tame A → Immediate h → FiniteDimensional K L →
    IntermediateField.adjoin M (Set.range (algebraMap L N)) = ⊤ →
    FiniteDimensional M N ∧ Module.finrank M N = Module.finrank K L ∧ Immediate k ∧
      ∀ b : M, OutsideCompletion V K b → OutsideCompletion W L (algebraMap M N b)

def finiteDescent : Prop :=
  ∀ {K H M : Type u} [Field K] [Field H] [Field M]
    [Algebra K H] [Algebra H M] [Algebra K M] [IsScalarTower K H M]
    {A : ValuationSubring K} {B : ValuationSubring H} {V : ValuationSubring M}
    (h : IsValuedEmbedding A B (algebraMap K H)),
    Tame A → IsRankOne (Gamma A) → ∀ p : ℕ, p.Prime → CharP (Residue A) p →
    Immediate h → ValuedFunctionField h → Algebra.trdeg K H = 1 →
    IsHenselization.{u,u,u} B V → (∃ b : H, OutsideCompletion B K b) →
    ∃ (L N : Type u) (_ : Field L) (_ : Field N)
      (_ : Algebra K L) (_ : Algebra M N) (_ : Algebra L N) (_ : Algebra K N)
      (_ : IsScalarTower K M N) (_ : IsScalarTower K L N)
      (D : ValuationSubring L) (W : ValuationSubring N)
      (_ : IsValuedEmbedding V W (algebraMap M N))
      (k : IsValuedEmbedding D W (algebraMap L N)),
      FiniteDimensional K L ∧ IsGalois K L ∧ Tame D ∧
      IntermediateField.adjoin M (Set.range (algebraMap L N)) = ⊤ ∧
      FiniteDimensional M N ∧ Module.finrank M N = Module.finrank K L ∧ Immediate k ∧
      ∃ x : N, Transcendental L x ∧ OutsideCompletion W L x ∧ GeneratedHensel W L x

end JointFoundations.FND03.Valued.Laws

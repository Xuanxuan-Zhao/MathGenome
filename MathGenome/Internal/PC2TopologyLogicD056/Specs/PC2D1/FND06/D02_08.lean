import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BadColors
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ApproxFixed

namespace PC2D1.FND06.D02_08
open PermutationSpace ApproxFixed
universe u v

/-- As in the paper, M has carrier ℕ and the class is its age, represented
by finite induced copies. The action space has arbitrary universe v. -/
def Expected.embeddingsAndFixedPoints : Prop :=
  ∀ {L : Type u} {a : L → ℕ} (M : Str a), Homogeneous M →
    ((∀ (K : Type v) [TopologicalSpace K] [CompactSpace K] [T2Space K] [Nonempty K]
      [MulAction (Aut M) K] [ContinuousSMul (Aut M) K],
      ∃ x : K, ∀ g : Aut M, g • x = x) ↔ Ramsey M)

end PC2D1.FND06.D02_08

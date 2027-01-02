import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import Mathlib.Topology.Perfect

namespace PC2D1.FND06.CantorInOpen.Expected
open PC2D1.FND05.SequenceTrees
universe u

/-- Relatively open sets in C have the form U ∩ C with U open. -/
def exists_embedding_inter : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {C U : Set X},
    Perfect C → IsOpen U → (U ∩ C).Nonempty →
      ∃ f : Cantor → X, Topology.IsEmbedding f ∧ Set.range f ⊆ U ∩ C

def exists_embedding : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [PerfectSpace X] {U : Set X},
    IsOpen U → U.Nonempty →
      ∃ f : Cantor → X, Topology.IsEmbedding f ∧ Set.range f ⊆ U

end PC2D1.FND06.CantorInOpen.Expected

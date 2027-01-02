import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BaireAlgebra
import Mathlib.Topology.Perfect

namespace PC2D1.FND06.C03_09Spec
open PC2D1.FND05.SequenceTrees TopologicalSpace Topology
universe u

def independent_points : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [Nonempty X] [PerfectSpace X]
    (R : Set (X × X)), R ∈ residual (X × X) →
    ∃ f : Cantor → X, IsEmbedding f ∧ ∀ x y, x ≠ y → (f x, f y) ∈ R

end PC2D1.FND06.C03_09Spec

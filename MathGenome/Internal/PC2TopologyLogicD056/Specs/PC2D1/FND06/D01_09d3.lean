import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalTrees
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.HomogeneousTuples
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Homogeneity

universe u
namespace PC2D1.FND06.StartingTree
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Omega

/-- D is the full stream space. The coanalytic set is presented by
the closed relation projecting onto its complement. -/
def Expected.startingTree : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E ZFC →
    ∀ o, leastInductive E o → ∀ k, measurableCardinal E k →
    ∀ X, (∃ a, E a X) → (sizeBelow E X o ∨ measureCardinality E X o) →
    ∀ D, (∀ x, E x D ↔ finiteSeq E X o x) →
    ∀ F, InternalTrees.ClosedOn E o X D F →
    ∃ T, Homogeneity.homogeneous E o X k T k ∧
      ∀ x, E x D → (Homogeneity.projects E o X k T x ↔ ¬ ∃ y, graphValue E F x y)

end PC2D1.FND06.StartingTree

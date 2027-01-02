import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Presented
import Mathlib.Topology.Perfect

namespace PC2D1.FND06.EffectivePerfect.Expected
open FND05 SequenceTrees Presented
universe u

/-- The dense sequence in D witnesses nonemptiness. Both orientations
of the graph use the same lightface relation with columns exchanged. -/
def isomorphism : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (D : Data X), Recursive none D →
    Perfect (Set.univ : Set X) →
    ∃ (e : X ≃ Baire) (G : Lightface.Relation 0 2), Lightface.Delta11 none G ∧
      ∀ x y, G Fin.elim0 ![y, canonical D x] ↔ e x = y

end PC2D1.FND06.EffectivePerfect.Expected

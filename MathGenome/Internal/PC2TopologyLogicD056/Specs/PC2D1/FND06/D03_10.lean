import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EffectivePerfect

namespace PC2D1.FND06.D03_10.Expected
open FND05 SequenceTrees Presented
universe u

def result : Prop :=
  EffectivePerfect.Expected.isomorphism.{u} ∧
  ∃ (X : Type) (t : TopologicalSpace X) (D : Data X), Recursive none D ∧
    Uncountable X ∧
    ¬ ∃ (e : X ≃ Baire) (G : Lightface.Relation 0 2), Lightface.Delta11 none G ∧
      ∀ x y, G Fin.elim0 ![y, canonical D x] ↔ e x = y

end PC2D1.FND06.D03_10.Expected

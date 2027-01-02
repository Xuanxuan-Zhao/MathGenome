import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic

namespace PC2D1.FND06.C04_04Spec
open PC2D1.FND05.SequenceTrees Topology
universe u

def howManyClasses : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (E : Setoid X),
    Analytic.coanalytic {p : X × X | E.r p.1 p.2} →
    (¬ Countable (Quotient E) ↔
      ∃ f : Cantor → X, IsEmbedding f ∧ ∀ x y, x ≠ y → ¬ E.r (f x) (f y))

end PC2D1.FND06.C04_04Spec

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_03

namespace PC2D1.FND06.TailEmbedding.Expected
open PC2D1.FND05.SequenceTrees
universe u

def embedding : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (E : Setoid X) (F : ℕ → Setoid X),
    (∀ x y, (F 0).r x y ↔ x = y) →
    (∀ n, MeasurableSet {p : X × X | (F n).r p.1 p.2}) →
    (∀ n x, Set.Finite {y | (F n).r x y}) →
    (∀ n m, n ≤ m → ∀ x y, (F n).r x y → (F m).r x y) →
    (∀ x y, E.r x y ↔ ∃ n, (F n).r x y) →
    ∃ f : X → Cantor, C04_01.BorelEmbedding E C04_03.E0 f

end PC2D1.FND06.TailEmbedding.Expected

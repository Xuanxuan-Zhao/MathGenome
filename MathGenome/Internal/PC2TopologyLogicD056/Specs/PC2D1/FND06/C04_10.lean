import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_03

namespace PC2D1.FND06.C04_10.Expected
open C04_01 C04_03 PC2D1.FND05.SequenceTrees
universe u v

def mutualEmbeddings : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] (E : Setoid X) (F : Setoid Y),
    MeasurableSet {p : X × X | E.r p.1 p.2} →
    MeasurableSet {p : Y × Y | F.r p.1 p.2} →
    Hyperfinite E → Hyperfinite F → ¬ Smooth E → ¬ Smooth F →
    (∃ f : X → Y, BorelEmbedding E F f) ∧ (∃ g : Y → X, BorelEmbedding F E g)

def nonsaturatedImage : Prop :=
  ∃ f : Cantor → Cantor, BorelEmbedding E0 E0 f ∧
    ∀ x, f x 0 = false ∧ (∀ n, f x (n+1) = x n) ∧
      ∃ y, E0.r (f x) y ∧ y ∉ Set.range f ∧ y 0 = true ∧ ∀ n, y (n+1) = x n

end PC2D1.FND06.C04_10.Expected

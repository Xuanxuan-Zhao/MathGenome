import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C04_03

namespace PC2D1.FND06.C04_05.Expected
open FND05.SequenceTrees
universe u

def glimmEffros : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (E : Setoid X), MeasurableSet {p : X × X | E.r p.1 p.2} →
    let embeds := ∃ f : Cantor → X, Continuous f ∧ Function.Injective f ∧
      ∀ a b, C04_03.E0.r a b ↔ E.r (f a) (f b)
    (C04_01.Smooth E ∨ embeds) ∧ ¬ (C04_01.Smooth E ∧ embeds)

end PC2D1.FND06.C04_05.Expected

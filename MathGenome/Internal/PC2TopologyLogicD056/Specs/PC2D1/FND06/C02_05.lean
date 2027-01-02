import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_01

namespace PC2D1.FND06.C02_05.Expected
open PC2D1.FND06.Analytic
universe u v

def simultaneousSeparation : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type v} [Countable ι] {A : ι → Set X}, (∀ i, analytic (A i)) →
    (⋂ i, A i) = ∅ → ∃ B : ι → Set X, (∀ i, MeasurableSet (B i)) ∧
      (∀ i, A i ⊆ B i) ∧ (⋂ i, B i) = ∅

def standardSimultaneousSeparation : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {ι : Type v} [Countable ι] {A : ι → Set X}, (∀ i, standardAnalytic (A i)) →
    (⋂ i, A i) = ∅ → ∃ B : ι → Set X, (∀ i, MeasurableSet (B i)) ∧
      (∀ i, A i ⊆ B i) ∧ (⋂ i, B i) = ∅

end PC2D1.FND06.C02_05.Expected

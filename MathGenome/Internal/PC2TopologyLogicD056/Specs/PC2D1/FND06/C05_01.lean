import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_10a

namespace PC2D1.FND06.C05_01.Expected
open TopologicalSpace
universe u v

def choosing : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [PolishSpace Y] [Nonempty Y],
    StandardBorelSpace (Closeds Y) ∧
    ∀ [MeasurableSpace Y] [BorelSpace Y] (X : Type v) [MeasurableSpace X]
      (F : X → Closeds Y), Measurable F → (∀ x, (F x : Set Y).Nonempty) →
      ∃ f : ℕ → X → Y, (∀ n, Measurable (f n)) ∧ (∀ n x, f n x ∈ F x) ∧
        ∀ x, closure (Set.range fun n => f n x) = (F x : Set Y)

end PC2D1.FND06.C05_01.Expected

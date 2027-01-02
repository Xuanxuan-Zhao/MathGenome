import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C05_04

namespace PC2D1.FND06.C05_05.Expected
open Spaces TopologicalSpace Set
universe u v

def arseninKunugui : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Set (X × Y)), MeasurableSet P →
    (∀ x, ∃ L : ℕ → Set Y, (∀ n, IsCompact (L n)) ∧ sectionAt P x = ⋃ n, L n) →
    (∃ K : ℕ → X → Compacts Y,
      (∀ e, @Measurable X (Compacts Y) _ (borel (Compacts Y)) (K e)) ∧
      ∀ x, sectionAt P x = ⋃ e, (K e x : Set Y)) ∧
    MeasurableSet (dom P) ∧
    ∃ f : dom P → Y, Measurable f ∧
      MeasurableSet (range fun x : dom P => (x.val, f x)) ∧
      IsUniformization P (range fun x : dom P => (x.val, f x))

end PC2D1.FND06.C05_05.Expected

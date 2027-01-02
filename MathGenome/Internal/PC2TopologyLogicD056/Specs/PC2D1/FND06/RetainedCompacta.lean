import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces

namespace PC2D1.FND06.RetainedCompacta.Expected
open Spaces
universe u v

def cover : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Set (X × Y)), MeasurableSet P →
    (∀ x, ∃ L : ℕ → Set Y, (∀ n, IsCompact (L n)) ∧ sectionAt P x = ⋃ n, L n) →
    ∃ R : ℕ → Set (X × Y), (∀ e, MeasurableSet (R e)) ∧
      (∀ e x, IsCompact (sectionAt (R e) x)) ∧ P = ⋃ e, R e

end PC2D1.FND06.RetainedCompacta.Expected

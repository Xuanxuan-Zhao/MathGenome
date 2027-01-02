import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.PartialNames
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D03_11a

namespace PC2D1.FND06.RetainedPoints
open FND05 Presented
universe u v

def Named {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Set (X × Y)) (D : Set (X × ℕ)) (G : Set (X × ℕ × Y)) : Prop :=
  ∃ (_ : TopologicalSpace X) (_ : TopologicalSpace Y),
    PolishSpace X ∧ BorelSpace X ∧ PolishSpace Y ∧ BorelSpace Y ∧
    ∃ (E : Data X) (F : Data Y) (Z : Set ℕ) (Q : Lightface.Relation 0 2),
      Recursive (some Z) E ∧ Recursive (some Z) F ∧ Lightface.Delta11 (some Z) Q ∧
      (∀ x y, (x,y) ∈ P ↔ Q Fin.elim0 ![canonical E x,canonical F y]) ∧
      ∀ x e y, (x,e,y) ∈ G ↔ (x,e) ∈ D ∧
        PartialNames.value (some Z) e (canonical E x) (canonical F y)

def Expected.retained : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] (P : Set (X × Y)),
    MeasurableSet P → (∀ x, (Spaces.sectionAt P x).Countable) →
    ∃ (D : Set (X × ℕ)) (G : Set (X × ℕ × Y)),
      MeasurableSet D ∧ MeasurableSet G ∧
      (∀ x e, (x,e) ∈ D ↔ ∃! y, (x,e,y) ∈ G) ∧
      (∀ x e y, (x,e,y) ∈ G → (x,e) ∈ D ∧ (x,y) ∈ P) ∧
      (∀ x y, (x,y) ∈ P → ∃ e, (x,e,y) ∈ G) ∧
      (Nonempty X → Nonempty Y → Named P D G)

end PC2D1.FND06.RetainedPoints

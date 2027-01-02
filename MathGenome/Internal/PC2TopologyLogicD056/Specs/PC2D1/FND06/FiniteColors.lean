import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import Mathlib.Data.Set.Card

namespace PC2D1.FND06.FiniteColors.Expected
open Spaces
universe u

/-- A standard Borel presentation includes the Borel space of any Polish space. -/
def coloring : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (G : Set (X × X)) (d : ℕ), MeasurableSet G →
    (∀ x, (x,x) ∉ G) → (∀ x y, (x,y) ∈ G → (y,x) ∈ G) →
    (∀ x, (sectionAt G x).Finite ∧ (sectionAt G x).ncard ≤ d) →
    ∃ c : X → Fin (d + 1), Measurable c ∧ ∀ x y, (x,y) ∈ G → c x ≠ c y

end PC2D1.FND06.FiniteColors.Expected

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces

namespace PC2D1.FND06.C05_03.Expected
open Spaces
universe u v

def enumeration : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] (P : Set (X × Y)),
    MeasurableSet P → (∀ x, (sectionAt P x).Countable) →
    ∃ (D : ℕ → Set X) (f : ∀ n, D n → Y),
      (∀ n, MeasurableSet (D n)) ∧ (∀ n, Measurable (f n)) ∧
      ∀ x y, (x,y) ∈ P ↔ ∃ n, ∃ h : x ∈ D n, f n ⟨x,h⟩ = y

def uniformization : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] (P : Set (X × Y)),
    MeasurableSet P → (∀ x, (sectionAt P x).Countable) →
    MeasurableSet (dom P) ∧ ∃ f : dom P → Y, Measurable f ∧ ∀ x, (x.val,f x) ∈ P

def rightInverse : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [StandardBorelSpace Y] (f : X → Y),
    Measurable f → (∀ y, (f ⁻¹' {y}).Countable) →
    MeasurableSet (Set.range f) ∧
      ∃ g : Set.range f → X, Measurable g ∧ ∀ y, f (g y) = y.val

end PC2D1.FND06.C05_03.Expected

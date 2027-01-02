import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic

namespace PC2D1.FND06.OpenSections.Expected
open Spaces Analytic TopologicalSpace Set
universe u v

def shrinkBasis : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Set (X × Y)), MeasurableSet P → (∀ x, IsOpen (sectionAt P x)) →
    ∀ V : ℕ → Set Y, IsTopologicalBasis (range V) →
    standardCoanalytic {p : X × ℕ | V p.2 ⊆ sectionAt P p.1} ∧
    ∃ B : ℕ → Set X, MeasurableSet {p : X × ℕ | p.1 ∈ B p.2} ∧
      (∀ i, MeasurableSet (B i)) ∧ (∀ i x, x ∈ B i → V i ⊆ sectionAt P x) ∧
      P = ⋃ i, B i ×ˢ V i

def openSections : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Set (X × Y)), MeasurableSet P → (∀ x, IsOpen (sectionAt P x)) →
    (∃ (V : ℕ → Set Y) (B : ℕ → Set X), IsTopologicalBasis (range V) ∧
      (∀ i, MeasurableSet (B i)) ∧ P = ⋃ i, B i ×ˢ V i) ∧
    MeasurableSet (dom P) ∧
    ∃ f : dom P → Y, Measurable f ∧
      MeasurableSet (range fun x : dom P => (x.val, f x)) ∧
      IsUniformization P (range fun x : dom P => (x.val, f x))

end PC2D1.FND06.OpenSections.Expected

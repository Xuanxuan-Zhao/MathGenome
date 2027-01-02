import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Configurations
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FiniteColors

namespace PC2D1.FND06.C04_09.Expected

open PC2D1.FND05.SequenceTrees Analytic GZero Spaces
universe u

def dichotomy : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {s : ℕ → Word Bool}, Admissible s → ∀ {G : Set (X × X)}, analytic G →
    (∀ x, (x,x) ∉ G) → (∀ x y, (x,y) ∈ G → (y,x) ∈ G) →
    let colorable := ∃ c : X → ℕ, (∀ i, @MeasurableSet X (borel X) {x | c x = i}) ∧
      ∀ x y, (x,y) ∈ G → c x ≠ c y
    let receives := ∃ f : Cantor → X, Continuous f ∧
      ∀ x y, Edge s x y → (f x, f y) ∈ G
    (colorable ∨ receives) ∧ ¬ (colorable ∧ receives)

def finiteColoring : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (G : Set (X × X)) (d : ℕ), MeasurableSet G →
    (∀ x, (x,x) ∉ G) → (∀ x y, (x,y) ∈ G → (y,x) ∈ G) →
    (∀ x, (sectionAt G x).Finite ∧ (sectionAt G x).ncard ≤ d) →
    ∃ c : X → Fin (d + 1), Measurable c ∧ ∀ x y, (x,y) ∈ G → c x ≠ c y

end PC2D1.FND06.C04_09.Expected

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Configurations

namespace PC2D1.FND06.GraphDichotomy.Expected
open PC2D1.FND05.SequenceTrees Analytic GZero
universe u

def dichotomy : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {s : ℕ → Word Bool}, Admissible s → ∀ {G : Set (X × X)}, analytic G →
    (∀ x, (x,x) ∉ G) → (∀ x y, (x,y) ∈ G → (y,x) ∈ G) →
    ((¬ ∃ c : X → ℕ, (∀ i, @MeasurableSet X (borel X) {x | c x = i}) ∧
      ∀ x y, (x,y) ∈ G → c x ≠ c y) ↔
    ∃ f : Cantor → X, Continuous f ∧ ∀ x y, Edge s x y → (f x, f y) ∈ G)

end PC2D1.FND06.GraphDichotomy.Expected

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic

namespace PC2D1.FND06.ClassicalReflection.Expected
open Analytic Spaces
universe u

def reflection : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] (Φ : Set X → Prop),
    (∀ (Z : Type) [TopologicalSpace Z] [PolishSpace Z] (F : Set (Z × X)),
      analytic F → analytic {z | ¬ Φ (sectionAt F z)}) →
    ∀ B : Set X, analytic B → Φ B →
      ∃ C : Set X, @MeasurableSet X (borel X) C ∧ B ⊆ C ∧ Φ C

end PC2D1.FND06.ClassicalReflection.Expected

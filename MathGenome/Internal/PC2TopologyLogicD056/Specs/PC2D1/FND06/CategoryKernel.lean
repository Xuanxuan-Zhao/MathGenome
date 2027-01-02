import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BaireAlgebra

namespace PC2D1.FND06.CategoryKernelSpec
open Spaces
universe u v

def borel_nonmeagre_sections : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {P : Set (X × Y)},
    @MeasurableSet _ (borel (X × Y)) P → ∀ {V : Set Y}, IsOpen V →
      @MeasurableSet X (borel X) {x | ¬ IsMeagre (sectionAt P x ∩ V)}

end PC2D1.FND06.CategoryKernelSpec

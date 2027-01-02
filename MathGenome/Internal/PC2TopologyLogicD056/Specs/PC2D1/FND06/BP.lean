import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BaireAlgebra

namespace PC2D1.FND06.BPSpec
open Spaces Filter
universe u v

def localize_nonmeagre : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {s : Set X},
    BaireMeasurableSet s → ¬ IsMeagre s →
      ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ IsMeagre (U \ s) ∧
        ∀ R ∈ residual X, (U ∩ s ∩ R).Nonempty

def kuratowski_ulam : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {s : Set (X × Y)}, BaireMeasurableSet s →
      (IsMeagre s ↔ ∀ᶠ x in residual X, IsMeagre (sectionAt s x))

end PC2D1.FND06.BPSpec

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import Mathlib.Probability.Kernel.Defs

namespace PC2D1.FND06.C05_06.Expected
open Spaces ProbabilityTheory
universe u v

def category : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {P : Set (X × Y)}, MeasurableSet P →
    (∀ x ∈ dom P, ¬ IsMeagre (sectionAt P x)) →
    MeasurableSet (dom P) ∧ ∃ G, MeasurableSet G ∧ IsUniformization P G

def positive : Prop :=
  ∀ {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    {P : Set (X × Y)}, MeasurableSet P →
    ∀ (κ : Kernel X Y) [IsMarkovKernel κ], (∀ x ∈ dom P, 0 < κ x (sectionAt P x)) →
    MeasurableSet (dom P) ∧ ∃ G, MeasurableSet G ∧ IsUniformization P G

end PC2D1.FND06.C05_06.Expected

import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic
import Mathlib.Probability.Kernel.Defs

namespace PC2D1.FND06.C05_09.Expected
open Spaces Analytic ProbabilityTheory FND05.SequenceTrees Set
universe u v

def category : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {P : Set (X × Y)}, coanalytic P →
    (∀ x, ¬ IsMeagre (sectionAt P x)) →
    ∃ G, @MeasurableSet _ (borel (X × Y)) G ∧ IsUniformization P G

def positive : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] {P : Set (X × Y)}, coanalytic P →
    ∀ (κ : Kernel X Y) [IsMarkovKernel κ], (∀ x, 0 < κ x (sectionAt P x)) →
    ∃ G, MeasurableSet G ∧ IsUniformization P G

def counterexample : Prop :=
  ∃ P : Set (Baire × Baire), analytic P ∧
    (∀ c, (sectionAt P c)ᶜ.Subsingleton) ∧ dom P = univ ∧
    (¬ ∃ f : Baire → Baire, Measurable f ∧ ∀ c, (c, f c) ∈ P) ∧
    ¬ ∃ G, MeasurableSet G ∧ IsUniformization P G

end PC2D1.FND06.C05_09.Expected

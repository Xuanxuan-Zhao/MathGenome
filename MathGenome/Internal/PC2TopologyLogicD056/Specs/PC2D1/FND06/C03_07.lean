import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.KernelSections

namespace PC2D1.FND06.C03_07.Expected
open Spaces Analytic ProbabilityTheory
universe u v

def analyticSize : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {A : Set (X × Y)}, analytic A →
    analytic {x | ¬ (sectionAt A x).Countable} ∧
    analytic {x | ¬ IsMeagre (sectionAt A x)} ∧
    ∀ {V : Set Y}, IsOpen V → analytic {x | IsMeagre ((sectionAt A x)ᶜ ∩ V)}

def borelCategory : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {A : Set (X × Y)},
    @MeasurableSet _ (borel (X × Y)) A →
    @MeasurableSet X (borel X) {x | ¬ IsMeagre (sectionAt A x)} ∧
    ∀ {V : Set Y}, IsOpen V →
      @MeasurableSet X (borel X) {x | IsMeagre ((sectionAt A x)ᶜ ∩ V)}

def measureTests : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Y] [BorelSpace Y] (κ : Kernel X Y) [IsMarkovKernel κ]
    {A : Set (X × Y)} (t : ℝ),
    (analytic A → analytic {x | t < (κ x).real (sectionAt A x)}) ∧
    (MeasurableSet A → MeasurableSet {x | t < (κ x).real (sectionAt A x)})

end PC2D1.FND06.C03_07.Expected

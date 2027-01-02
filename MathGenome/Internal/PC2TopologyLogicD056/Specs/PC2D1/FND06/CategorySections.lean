import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Analytic

namespace PC2D1.FND06.CategorySections.Expected
open Spaces Analytic
universe u v

def analyticComeager : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {A : Set (X × Y)},
    analytic A → ∀ {V : Set Y}, IsOpen V →
    analytic {x | IsMeagre ((sectionAt A x)ᶜ ∩ V)}

def analyticNonmeager : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {A : Set (X × Y)},
    analytic A →
    analytic {x | ¬ IsMeagre (sectionAt A x)}

def borelComeager : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {A : Set (X × Y)},
    @MeasurableSet _ (borel (X × Y)) A → ∀ {V : Set Y}, IsOpen V →
    @MeasurableSet X (borel X) {x | IsMeagre ((sectionAt A x)ᶜ ∩ V)}

def borelNonmeager : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {A : Set (X × Y)},
    @MeasurableSet _ (borel (X × Y)) A →
    @MeasurableSet X (borel X) {x | ¬ IsMeagre (sectionAt A x)}

end PC2D1.FND06.CategorySections.Expected

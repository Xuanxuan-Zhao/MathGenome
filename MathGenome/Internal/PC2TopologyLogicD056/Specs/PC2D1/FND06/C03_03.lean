import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BaireAlgebra

namespace PC2D1.FND06.CategoryInProductSpec
open Spaces Filter
open scoped symmDiff
universe u v

def meagre : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (s : Set X),
    IsMeagre s ↔ ∃ S : Set (Set X), (∀ t ∈ S, IsNowhereDense t) ∧ S.Countable ∧ s = ⋃₀ S

def baireProperty : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (s : Set X),
    BaireMeasurableSet s ↔ ∃ U : Set X, IsOpen U ∧ IsMeagre (s ∆ U)

def sigmaAlgebra : Prop :=
  ∀ (X : Type u) [TopologicalSpace X], ∃ m : MeasurableSpace X,
    borel X ≤ m ∧ ∀ s : Set X, @MeasurableSet X m s ↔ BaireMeasurableSet s

def sections : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {P : Set (X × Y)}, BaireMeasurableSet P →
      (IsMeagre P ↔ ∀ᶠ x in residual X, IsMeagre (sectionAt P x))

def borelTest : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {P : Set (X × Y)},
    @MeasurableSet _ (borel (X × Y)) P → ∀ {V : Set Y}, IsOpen V →
      @MeasurableSet X (borel X) {x | ¬ IsMeagre (sectionAt P x ∩ V)}

def emptyTest : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace Y] (P : Set (X × Y)),
    {x | ¬ IsMeagre (sectionAt P x ∩ ∅)} = (∅ : Set X)

end PC2D1.FND06.CategoryInProductSpec

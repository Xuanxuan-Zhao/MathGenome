import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C03_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.BP
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CategoryKernel

namespace PC2D1.FND06.CategoryInProduct
open Spaces Filter
open scoped symmDiff
universe u v

theorem meagre :
  ∀ {X : Type u} [TopologicalSpace X] (s : Set X),
    IsMeagre s ↔ ∃ S : Set (Set X), (∀ t ∈ S, IsNowhereDense t) ∧ S.Countable ∧ s = ⋃₀ S :=
  @meagre_iff_countable_union

theorem baireProperty :
  ∀ {X : Type u} [TopologicalSpace X] (s : Set X),
    BaireMeasurableSet s ↔ ∃ U : Set X, IsOpen U ∧ IsMeagre (s ∆ U) :=
  @baire_iff_open_symmDiff

theorem sigmaAlgebra :
  ∀ (X : Type u) [TopologicalSpace X], ∃ m : MeasurableSpace X,
    borel X ≤ m ∧ ∀ s : Set X, @MeasurableSet X m s ↔ BaireMeasurableSet s :=
  baire_sigma_algebra

theorem sections :
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {P : Set (X × Y)}, BaireMeasurableSet P →
      (IsMeagre P ↔ ∀ᶠ x in residual X, IsMeagre (sectionAt P x)) :=
  @kuratowski_ulam

theorem borelTest :
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y] {P : Set (X × Y)},
    @MeasurableSet _ (borel (X × Y)) P → ∀ {V : Set Y}, IsOpen V →
      @MeasurableSet X (borel X) {x | ¬ IsMeagre (sectionAt P x ∩ V)} :=
  @borel_nonmeagre_sections

theorem emptyTest :
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace Y] (P : Set (X × Y)),
    {x | ¬ IsMeagre (sectionAt P x ∩ ∅)} = (∅ : Set X) :=
  by
  intro X Y _ P
  ext x
  simp [IsMeagre.empty]

end PC2D1.FND06.CategoryInProduct

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Cones
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Filtered

open CategoryTheory
namespace JointFoundations.FND08

universe w v u i j

/-- Nonempty, with common targets for pairs and postcomposition equalizing parallel pairs. -/
abbrev Filtered (I : Type u) [Category.{v} I] : Prop := IsFiltered I

/-- All diagrams with fewer than κ arrows admit cocones, including the empty diagram. -/
abbrev CardinalFiltered (I : Type u) [Category.{v} I] (κ : Cardinal.{w})
    [Fact κ.IsRegular] : Prop := IsCardinalFiltered I κ

attribute [local instance] Cardinal.fact_isRegular_aleph0

theorem cardinalFiltered_aleph0_iff (I : Type u) [Category.{v} I] :
    CardinalFiltered I Cardinal.aleph0.{w} ↔ Filtered I :=
  isCardinalFiltered_aleph0_iff I

variable {I : Type u} [Category.{v} I] {κ : Cardinal.{w}} [Fact κ.IsRegular]
  [IsCardinalFiltered I κ]

theorem cardinalFiltered_cocone {J : Type i} [Category.{j} J] (F : J ⥤ I)
    (h : HasCardinalLT (Arrow J) κ) : Nonempty (Cocones F) :=
  ⟨IsCardinalFiltered.cocone F h⟩

theorem cardinalFiltered_commonTarget {A : Type i} (X : A → I)
    (h : HasCardinalLT A κ) : ∃ t : I, Nonempty (∀ a, X a ⟶ t) :=
  ⟨IsCardinalFiltered.max X h, ⟨IsCardinalFiltered.toMax X h⟩⟩

/-- A single postcomposition works even when the sources vary with the pair. -/
theorem cardinalFiltered_equalize {A : Type i} {X : A → I} {t : I}
    (f g : ∀ a, X a ⟶ t) (h : HasCardinalLT A κ) :
    ∃ (s : I) (p : t ⟶ s), ∀ a, f a ≫ p = g a ≫ p :=
  IsCardinalFiltered.multicoequalizer f g h

end JointFoundations.FND08

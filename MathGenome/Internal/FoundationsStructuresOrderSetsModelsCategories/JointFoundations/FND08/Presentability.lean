import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Filtered
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Presentability

open CategoryTheory
namespace JointFoundations.FND08

universe w u v

/-- Count every arrow of the indexing category, including identities. -/
abbrev CardinalSmall (J : Type u) [Category.{v} J] (κ : Cardinal.{w})
    [Fact κ.IsRegular] : Prop := HasCardinalLT (Arrow J) κ

/-- Hom out of X preserves small κ-filtered colimits. -/
abbrev CardinalPresentable {C : Type u} [Category.{w} C] (X : C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] : Prop := IsCardinalPresentable X κ

abbrev CardinalAccessibleCategory (C : Type u) [Category.{w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] : Prop := IsCardinalAccessibleCategory C κ

abbrev CardinalLocallyPresentable (C : Type u) [Category.{w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] : Prop := IsCardinalLocallyPresentable C κ

abbrev AccessibleFunctor {C : Type u} [Category.{w} C] {D : Type v} [Category.{w} D]
    (F : C ⥤ D) : Prop := Functor.IsAccessible.{w} F

/-- Share the presheaf predicate and hence the full subcategory with downstream Specs. -/
abbrev IsCardinalInd (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    ObjectProperty (Aᵒᵖ ⥤ Type w) :=
  Specs.JointFoundations.FND08.IsCardinalInd A κ

abbrev CardinalInd (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular] :=
  (IsCardinalInd A κ).FullSubcategory

/-- Yoneda with codomain restricted to the κ-Ind completion. -/
def cardinalIndYoneda (A : Type w) [SmallCategory A] (κ : Cardinal.{w}) [Fact κ.IsRegular] :
    A ⥤ CardinalInd A κ :=
  Specs.JointFoundations.FND08.cardinalIndYoneda A κ

end JointFoundations.FND08

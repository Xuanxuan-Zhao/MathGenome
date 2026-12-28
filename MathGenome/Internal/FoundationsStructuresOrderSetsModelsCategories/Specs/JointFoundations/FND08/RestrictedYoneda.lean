import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IndElements
import Mathlib.CategoryTheory.Presentable.Dense

open CategoryTheory Limits
namespace Specs.JointFoundations.FND08
universe w u
variable {A : Type w} [SmallCategory A] {C : Type u} [Category.{w} C]

/-- The value at a is Hom(i a, -) in the original small universe. -/
abbrev restrictedYoneda (i : A ⥤ C) : C ⥤ Aᵒᵖ ⥤ Type w :=
  yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj i.op

/-- Repetitions among representatives are allowed. DenseAt is the universal
property of the cocone with legs f indexed by pairs (a, f : i a ⟶ X). -/
def restrictedYonedaRecognition : Prop :=
  ∀ {A : Type w} [SmallCategory A] {C : Type u} [Category.{w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory C κ]
    (i : A ⥤ C) [i.Full] [i.Faithful]
    (_ : ∀ X, i.essImage X ↔ IsCardinalPresentable X κ),
    (restrictedYoneda i).Full ∧ (restrictedYoneda i).Faithful ∧
    (∀ P, (restrictedYoneda i).essImage P ↔ IsCardinalInd A κ P) ∧
    (∀ X : C, IsCardinalInd A κ ((restrictedYoneda i).obj X) ∧
      (∃ e : Elements ((restrictedYoneda i).obj X) ≌ CostructuredArrow i X,
        Nonempty (e.functor ⋙ CostructuredArrow.proj i X ≅
          elementsProjection ((restrictedYoneda i).obj X))) ∧
      IsCardinalFiltered (CostructuredArrow i X) κ ∧ Nonempty (i.DenseAt X))

end Specs.JointFoundations.FND08

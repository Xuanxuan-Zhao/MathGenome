import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.RestrictedImage

open CategoryTheory
namespace Specs.JointFoundations.FND08
universe w u

/-- A reflection whose inclusion preserves small κ-filtered colimits
gives local presentability at that same cardinal. -/
def reflectivePresheafRecognition : Prop :=
  ∀ {A : Type w} [SmallCategory A] {C : Type u} [Category.{w} C]
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (L : (Aᵒᵖ ⥤ Type w) ⥤ C) (I : C ⥤ Aᵒᵖ ⥤ Type w)
    [I.Full] [I.Faithful] [I.IsCardinalAccessible κ],
    (L ⊣ I) → IsCardinalLocallyPresentable C κ

/-- FND08-D02-03. Full faithfulness and the precise essential image
express the identification with the full Ind subcategory. -/
def locallyPresentableRecognition : Prop :=
  restrictedYonedaRecognition.{w,u} ∧ restrictedImage.{w,u} ∧
    reflectivePresheafRecognition.{w,u}

end Specs.JointFoundations.FND08

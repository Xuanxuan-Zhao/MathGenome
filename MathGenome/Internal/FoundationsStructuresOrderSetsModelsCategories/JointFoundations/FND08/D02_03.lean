import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D02_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.RestrictedImage
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Adjunction

open CategoryTheory
namespace JointFoundations.FND08
universe w u

theorem reflectivePresheafRecognition :
    Specs.JointFoundations.FND08.reflectivePresheafRecognition.{w,u} := by
  intro A _ C _ κ _ L I _ _ _ adj
  have : IsCardinalLocallyPresentable (Aᵒᵖ ⥤ Type w) κ := inferInstance
  exact adj.isCardinalLocallyPresentable κ

theorem locallyPresentableRecognition :
    Specs.JointFoundations.FND08.locallyPresentableRecognition.{w,u} :=
  ⟨restrictedYonedaRecognition, restrictedImage, reflectivePresheafRecognition⟩

end JointFoundations.FND08

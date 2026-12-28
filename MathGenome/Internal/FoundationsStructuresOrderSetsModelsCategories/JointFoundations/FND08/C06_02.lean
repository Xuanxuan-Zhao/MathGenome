import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.Plus
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.C06_02
import Mathlib.CategoryTheory.Sites.LeftExact

open CategoryTheory CategoryTheory.Limits
namespace JointFoundations.FND08

universe w v u

theorem plusProperties :
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (F : Cᵒᵖ ⥤ Type (max u v w)),
    SiteSeparated J ((sitePlus J).obj F) ∧
    (SiteSeparated J F → SiteSheaf J ((sitePlus J).obj F)) ∧
    SiteSheaf J ((sitePlus J).obj ((sitePlus J).obj F)) := by
  intro C inst J F
  exact ⟨plusSeparated J F, plusSheaf J F, plusSheaf J _ (plusSeparated J F)⟩

theorem plusExtension :
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (F G : Cᵒᵖ ⥤ Type (max u v w)), SiteSheaf J G →
    ∀ f : F ⟶ G, ∃! g : (sitePlus J).obj F ⟶ G, (sitePlusUnit J).app F ≫ g = f := by
  intro C inst J F G hG f
  have h := (siteSheaf_iff J G).mp hG
  exact ⟨J.plusLift f h, J.toPlus_plusLift f h, J.plusLift_unique f h⟩

theorem doublePlusReflection :
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C),
    let A := plusPlusSheaf J (Type (max u v w))
    let U := sheafToPresheaf J (Type (max u v w))
    (A ⋙ U = sitePlus J ⋙ sitePlus J) ∧
    (∃ adj : A ⊣ U, ∀ F, adj.unit.app F =
      (sitePlusUnit J).app F ≫ (sitePlusUnit J).app ((sitePlus J).obj F)) ∧
    PreservesFiniteLimits (sitePlus.{w} J) ∧ PreservesFiniteLimits A := by
  intro C inst J
  refine ⟨rfl, ⟨plusPlusAdjunction J _, ?_⟩, ?_, ?_⟩
  · intro F
    change J.toSheafify F ≫ 𝟙 (J.sheafify F) = J.toPlus F ≫ J.toPlus (J.plusObj F)
    rw [Category.comp_id]
    change J.toPlus F ≫ J.plusMap (J.toPlus F) = J.toPlus F ≫ J.toPlus (J.plusObj F)
    rw [J.plusMap_toPlus]
  · unfold sitePlus
    infer_instance
  · infer_instance

end JointFoundations.FND08

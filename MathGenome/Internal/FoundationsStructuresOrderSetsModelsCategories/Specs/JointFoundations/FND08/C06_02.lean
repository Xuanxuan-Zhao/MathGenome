import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Plus
import Mathlib.CategoryTheory.Sites.LeftExact

open CategoryTheory CategoryTheory.Limits
namespace Specs.JointFoundations.FND08

universe w v u

def plusProperties : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (F : Cᵒᵖ ⥤ Type (max u v w)),
    SiteSeparated J ((sitePlus J).obj F) ∧
    (SiteSeparated J F → SiteSheaf J ((sitePlus J).obj F)) ∧
    SiteSheaf J ((sitePlus J).obj ((sitePlus J).obj F))

def plusExtension : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (F G : Cᵒᵖ ⥤ Type (max u v w)), SiteSheaf J G →
    ∀ f : F ⟶ G, ∃! g : (sitePlus J).obj F ⟶ G, (sitePlusUnit J).app F ≫ g = f

def doublePlusReflection : Prop :=
  ∀ {C : Type u} [Category.{v} C] (J : GrothendieckTopology C),
    let A := plusPlusSheaf J (Type (max u v w))
    let U := sheafToPresheaf J (Type (max u v w))
    (A ⋙ U = sitePlus J ⋙ sitePlus J) ∧
    (∃ adj : A ⊣ U, ∀ F, adj.unit.app F =
      (sitePlusUnit J).app F ≫ (sitePlusUnit J).app ((sitePlus J).obj F)) ∧
    PreservesFiniteLimits (sitePlus.{w} J) ∧ PreservesFiniteLimits A

end Specs.JointFoundations.FND08

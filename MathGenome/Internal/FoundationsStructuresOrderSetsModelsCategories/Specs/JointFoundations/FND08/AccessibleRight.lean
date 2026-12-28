import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Presentability

open CategoryTheory
namespace Specs.JointFoundations.FND08
universe w u v

def accessibleRightType : Prop :=
  ∀ {C : Type u} [Category.{w} C] {D : Type v} [Category.{w} D]
    [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D]
    {F : D ⥤ C} {G : C ⥤ D}, (F ⊣ G) → AccessibleFunctor G

end Specs.JointFoundations.FND08

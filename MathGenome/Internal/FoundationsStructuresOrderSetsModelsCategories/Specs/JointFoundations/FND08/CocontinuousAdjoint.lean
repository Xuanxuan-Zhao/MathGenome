import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Presentability
import Mathlib.CategoryTheory.Adjunction.Basic

open CategoryTheory Limits
namespace Specs.JointFoundations.FND08
universe w u v z

/-- Small colimits use the same universe as presentability and the small hom sets. -/
def cocontinuousAdjoint : Prop :=
  ∀ {C : Type u} [Category.{w} C] [IsLocallyPresentable.{w} C]
    {D : Type v} [Category.{z} D] [LocallySmall.{w} D] (F : C ⥤ D),
    F.IsLeftAdjoint ↔ PreservesColimitsOfSize.{w,w} F

end Specs.JointFoundations.FND08

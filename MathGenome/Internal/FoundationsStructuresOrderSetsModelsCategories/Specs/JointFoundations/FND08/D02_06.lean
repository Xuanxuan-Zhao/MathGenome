import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.PresentableComplete

open CategoryTheory Limits
namespace Specs.JointFoundations.FND08
universe w u v z

def hasRightAdjointIffPreservesColimits : Prop :=
  ∀ {C : Type u} [Category.{w} C] [IsLocallyPresentable.{w} C]
    {D : Type v} [Category.{z} D] [LocallySmall.{w} D] (F : C ⥤ D),
    F.IsLeftAdjoint ↔ PreservesColimitsOfSize.{w,w} F

def locallyPresentableComplete : Prop :=
  ∀ (C : Type u) [Category.{w} C] [IsLocallyPresentable.{w} C],
    HasLimitsOfSize.{w,w} C

def hasLeftAdjointIffPreservesLimitsAndAccessible : Prop :=
  ∀ {C : Type u} [Category.{w} C] {D : Type v} [Category.{w} D]
    [IsLocallyPresentable.{w} C] [IsLocallyPresentable.{w} D] (G : C ⥤ D),
    G.IsRightAdjoint ↔ PreservesLimitsOfSize.{w,w} G ∧ AccessibleFunctor G

end Specs.JointFoundations.FND08

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.CocontinuousAdjoint

open CategoryTheory Limits

namespace Specs.JointFoundations.FND08
universe w u

def presentableDiagonal : Prop :=
  ∀ (C : Type u) [Category.{w} C] [IsLocallyPresentable.{w} C]
    (J : Type w) [SmallCategory J],
    LocallySmall.{w} (J ⥤ C) ∧
    PreservesColimitsOfSize.{w,w} (Functor.const J : C ⥤ J ⥤ C) ∧
    (Functor.const J : C ⥤ J ⥤ C).IsLeftAdjoint

def diagonalCounitLimit : Prop :=
  ∀ {C : Type u} [Category.{w} C] {J : Type w} [SmallCategory J]
    {R : (J ⥤ C) ⥤ C} (a : Functor.const J ⊣ R) (D : J ⥤ C),
    Nonempty (IsLimit (⟨R.obj D, a.counit.app D⟩ : Cone D))

def presentableComplete : Prop :=
  ∀ (C : Type u) [Category.{w} C] [IsLocallyPresentable.{w} C],
    HasLimitsOfSize.{w,w} C

end Specs.JointFoundations.FND08

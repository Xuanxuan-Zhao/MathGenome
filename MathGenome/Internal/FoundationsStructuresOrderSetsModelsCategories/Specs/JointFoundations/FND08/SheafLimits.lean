import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Sites
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Pointwise
import Mathlib.CategoryTheory.Limits.Preserves.Basic

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe i j u v w

def SheafLimits : Prop :=
  ∀ {K : Type i} [Category.{j} K] {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (F : K ⥤ SetSheaves.{w} J),
    let U := sheafToPresheaf J (Type w)
    let ev := evaluation Cᵒᵖ (Type w)
    (∀ X, HasLimit ((F ⋙ U) ⋙ ev.obj X)) →
    HasLimit F ∧ PreservesLimit F U ∧
    (∀ X, PreservesLimit (F ⋙ U) (ev.obj X)) ∧
    (∀ s : Cone (F ⋙ U), IsLimit s → SiteSheaf J s.pt ∧
      ∃ t : Cone F, U.mapCone t = s ∧ Nonempty (IsLimit t))

def SmallSheafLimits : Prop :=
  ∀ {K : Type w} [SmallCategory K] {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (F : K ⥤ SetSheaves.{w} J),
    HasLimit F ∧ PreservesLimit F (sheafToPresheaf J (Type w)) ∧
      ∀ X, PreservesLimit (F ⋙ sheafToPresheaf J (Type w))
        ((evaluation Cᵒᵖ (Type w)).obj X)

end Specs.JointFoundations.FND08

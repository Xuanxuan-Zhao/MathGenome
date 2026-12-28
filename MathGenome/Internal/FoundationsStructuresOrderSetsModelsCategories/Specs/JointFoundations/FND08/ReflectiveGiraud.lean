import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ReflectiveLimits
import Mathlib.CategoryTheory.Yoneda

open CategoryTheory

namespace Specs.JointFoundations.FND08
universe w v u

/-- FND08-D03-04, (ii) implies (iii), including universal coequalizers
and universal small coproducts for arbitrary index types, even empty. -/
def reflectiveGiraud : Prop :=
  ∀ (E : Type u) [Category.{v} E], GiraudReflective.{w} E → GiraudIntrinsic.{w} E

/-- The specific family supplied by the presentation in (ii). -/
def reflectedRepresentablesGenerate : Prop :=
  ∀ (E : Type u) [Category.{v} E] (C : Type w) [SmallCategory C]
    (i : E ⥤ (Cᵒᵖ ⥤ Type w)) (a : (Cᵒᵖ ⥤ Type w) ⥤ E)
    [i.Faithful] (_ : a ⊣ i) (X Y : E) (f g : X ⟶ Y),
    (∀ (c : C) (h : a.obj (yoneda.obj c) ⟶ X), h ≫ f = h ≫ g) → f = g

end Specs.JointFoundations.FND08

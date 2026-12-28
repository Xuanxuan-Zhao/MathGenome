import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Giraud
import Mathlib.CategoryTheory.Comma.Over.Pullback

open CategoryTheory CategoryTheory.Limits

namespace Specs.JointFoundations.FND08

universe w v u j k

/-- Computation for any diagram for which the indicated presheaf construction exists.
The reflected diagram is identified with the original by the adjunction counit. -/
def reflectiveComputation : Prop :=
  ∀ (E : Type u) [Category.{v} E] (C : Type w) [SmallCategory C]
    (i : E ⥤ (Cᵒᵖ ⥤ Type w)) (a : (Cᵒᵖ ⥤ Type w) ⥤ E)
    [i.Full] [i.Faithful] (_ : a ⊣ i)
    (J : Type j) [Category.{k} J] (F : J ⥤ E),
    (HasLimit (F ⋙ i) → HasLimit F) ∧ PreservesLimit F i ∧
    (HasColimit (F ⋙ i) → HasColimit F) ∧
    (∀ c : Cocone (F ⋙ i), IsColimit c → Nonempty (IsColimit (a.mapCocone c)))

/-- Small completeness, cocompleteness, and stability under every change of base. -/
def reflectiveLimits : Prop :=
  ∀ (E : Type u) [Category.{v} E], GiraudReflective.{w} E →
    HasLimitsOfSize.{w,w} E ∧ HasColimitsOfSize.{w,w} E ∧
    HasFiniteLimits E ∧
    (∀ (J : Type w) [SmallCategory J] (F : J ⥤ E) (c : Cocone F),
      IsColimit c → IsUniversalColimit c) ∧
    (∀ [HasPullbacks E] (X Y : E) (f : X ⟶ Y),
      PreservesColimitsOfSize.{w,w} (Over.pullback f))

end Specs.JointFoundations.FND08

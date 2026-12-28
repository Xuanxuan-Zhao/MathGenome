import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.Accessibility
import Mathlib.Basic.ExistsUnique

namespace JointFoundations.FND01.Specs

universe u v

/-- FND01-C04-03, with well-foundedness expressed by total accessibility. -/
def existsUnique_wellFoundedRecursion : Prop :=
  ∀ {A : Type u} (R : A → A → Prop), (∀ x, x ∈ accessibleSet R) →
    ∀ (B : A → Type v) (Φ : (x : A) → ((y : {y // R y x}) → B y.val) → B x),
      ∃! f : (x : A) → B x, ∀ x, f x = Φ x (fun y => f y.val)

end JointFoundations.FND01.Specs

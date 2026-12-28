import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.Accessibility

namespace JointFoundations.FND01.Specs

universe u v

def all_accessible_iff_induction : Prop :=
  ∀ {A : Type u} (R : A → A → Prop),
    (∀ x, x ∈ accessibleSet R) ↔
      ∀ P : A → Prop, (∀ x, (∀ y, R y x → P y) → P x) → ∀ x, P x

def induction_iff_minimal : Prop :=
  ∀ {A : Type u} (R : A → A → Prop),
    (∀ P : A → Prop, (∀ x, (∀ y, R y x → P y) → P x) → ∀ x, P x) ↔
      ∀ U : Set A, U.Nonempty → ∃ x ∈ U, ∀ y, R y x → y ∉ U

def wellFounded_of_predecessor_map : Prop :=
  ∀ {A : Type u} {B : Type v} (R : A → A → Prop) (S : B → B → Prop) (f : B → A),
    (∀ y x, S y x → R (f y) (f x)) → WellFounded R → WellFounded S

def wellFounded_of_subrelation : Prop :=
  ∀ {A : Type u} (R S : A → A → Prop),
    (∀ y x, S y x → R y x) → WellFounded R → WellFounded S

end JointFoundations.FND01.Specs

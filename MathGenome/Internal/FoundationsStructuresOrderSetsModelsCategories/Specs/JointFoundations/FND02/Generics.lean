import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Posets
import Mathlib.Data.Set.Countable

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Forcing
namespace Specs.JointFoundations.FND02.Forcing

/-- External countable dense-set construction. The order only needs to be
reflexive and transitive on the carrier. -/
def countableDenseFilter_type : Prop :=
  ∀ {M : Type w} (P : Set M) (r : M → M → Prop),
    (∀ x ∈ P, r x x) →
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, r x y → r y z → r x z) →
    ∀ (F : Set (Set M)), F.Countable →
    (∀ D ∈ F, D ⊆ P ∧ ∀ x ∈ P, ∃ y ∈ D, r y x) →
    ∀ p ∈ P, ∃ G : Set M, G ⊆ P ∧ p ∈ G ∧
      (∀ x ∈ G, ∀ y ∈ P, r x y → y ∈ G) ∧
      (∀ x ∈ G, ∀ y ∈ G, ∃ z ∈ G, r z x ∧ r z y) ∧
      ∀ D ∈ F, ∃ x ∈ G, x ∈ D

/-- M is the ground domain. Countability and the filter are external. -/
def existsGenericThrough_type : Prop :=
  ∀ {M : Type w} [Countable M] (E : M → M → Prop) (P R one p : M),
    isForcing E P R one → E p P → ∃ G : Set M, genericOver E P R G ∧ p ∈ G

def genericMeetsBelow_type : Prop :=
  ∀ {M : Type w} [Nonempty M] (E : M → M → Prop) (P R one p D : M) (G : Set M),
    modelsZF E → isForcing E P R one → genericOver E P R G → p ∈ G →
    denseBelow E P R D p → ∃ q ∈ G, E q D ∧ stronger E R q p

end Specs.JointFoundations.FND02.Forcing

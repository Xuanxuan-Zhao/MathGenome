import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.FixedFrame
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D02_01

open TopologicalSpace
universe u

namespace Specs.JointFoundations.FND07.Frames

def openSublocale : Prop :=
  ∀ {L : Type u} [Order.Frame L] (a : L),
    ∃ j : Nucleus L, (∀ x, j x = implication a x) ∧
      ∃ e : Set.range j ≃o Set.Iic a,
        (∀ x, (e x).val = a ⊓ x.val) ∧
        (∀ y, (e.symm y).val = implication a y.val)

def closedSublocale : Prop :=
  ∀ {L : Type u} [Order.Frame L] (a : L),
    ∃ j : Nucleus L, (∀ x, j x = a ⊔ x) ∧
      ∃ e : Set.range j ≃o Set.Ici a,
        (∀ x, (e x).val = x.val) ∧ (∀ y, (e.symm y).val = y.val)

def openSubspace : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (U : Opens X),
    ∃ e : Set.Iic U ≃o Opens ↥(U : Set X),
      (∀ V, (e V : Set ↥(U : Set X)) = Subtype.val ⁻¹' (V.val : Set X)) ∧
      (∀ W, ((e.symm W).val : Set X) = Subtype.val '' (W : Set ↥(U : Set X)))

def closedSubspace : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] (U : Opens X),
    ∃ e : Set.Ici U ≃o Opens ↥((U : Set X)ᶜ),
      ∀ V : Opens X, (e ⟨U ⊔ V, show U ≤ U ⊔ V from le_sup_left⟩ : Set ↥((U : Set X)ᶜ)) =
        Subtype.val ⁻¹' (V : Set X)

end Specs.JointFoundations.FND07.Frames

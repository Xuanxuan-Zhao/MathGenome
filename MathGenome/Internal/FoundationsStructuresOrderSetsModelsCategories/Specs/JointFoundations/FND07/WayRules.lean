import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.WayBelow

universe u

namespace Specs.JointFoundations.FND07

def le_of_wayBelowType : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsDcpo P → ∀ {a x : P}, WayBelow a x → a ≤ x

def wayBelow_monoType : Prop :=
  ∀ {P : Type u} [PartialOrder P], IsDcpo P → ∀ {l a x v : P},
    l ≤ a → WayBelow a x → x ≤ v → WayBelow l v

end Specs.JointFoundations.FND07

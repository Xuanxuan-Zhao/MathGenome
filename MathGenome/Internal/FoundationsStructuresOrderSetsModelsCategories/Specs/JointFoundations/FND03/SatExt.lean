import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Types

open FirstOrder FirstOrder.Language Cardinal
universe u v w z
namespace Specs.JointFoundations.FND03

def saturatedExtension_type : Prop :=
  ∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] [Nonempty M]
    (κ : Cardinal.{z}), ℵ₀ ≤ κ →
    ∃ (N : Type (max u v w z)) (_ : L.Structure N) (_ : Nonempty N),
      Nonempty (M ↪ₑ[L] N) ∧ IsSaturated_value L N κ

end Specs.JointFoundations.FND03

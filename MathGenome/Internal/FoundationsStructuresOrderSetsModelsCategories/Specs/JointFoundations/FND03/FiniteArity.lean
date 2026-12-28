import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stability

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w

namespace Specs.JointFoundations.FND03

def StabilityCardinal_finiteArity_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {κ : Cardinal.{w}},
    CompleteWithInfiniteModel_value T → StabilityCardinal_value T κ →
    ∀ (M : Theory.ModelType.{u,v,max u v w} T) (A : Set M),
      #A ≤ lift.{max u v} κ → ∀ n : ℕ, #(TypesOver L A n) ≤ lift.{max u v} κ

end Specs.JointFoundations.FND03

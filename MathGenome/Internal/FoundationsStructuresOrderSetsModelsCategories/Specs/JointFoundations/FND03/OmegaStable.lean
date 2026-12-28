import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stability

open FirstOrder FirstOrder.Language Cardinal
universe u v w

namespace Specs.JointFoundations.FND03

/-- FND03-C05-02, categoricity clause under the chapter conventions. -/
def omegaStable_of_categorical_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory),
    CompleteWithInfiniteModel_value T →
    ∀ κ : Cardinal.{w}, ℵ₀ < κ → CategoricalIn_value T κ → OmegaStable_value T

end Specs.JointFoundations.FND03

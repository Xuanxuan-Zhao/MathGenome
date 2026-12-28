import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stability

open FirstOrder FirstOrder.Language Cardinal
universe u v w

namespace Specs.JointFoundations.FND03

def stability_and_categoricity_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory), CompleteWithInfiniteModel_value T →
    (Stable_value T ↔ ∀ {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)),
      ¬ HasOrderProperty_value T φ) ∧
    (∀ [Countable L.Symbols] (κ : Cardinal.{w}), ℵ₀ < κ →
      CategoricalIn_value T κ → OmegaStable_value T)

end Specs.JointFoundations.FND03

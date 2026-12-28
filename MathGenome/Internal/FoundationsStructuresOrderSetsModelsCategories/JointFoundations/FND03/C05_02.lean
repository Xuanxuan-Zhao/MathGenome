import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.NoOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.OmegaStable

open FirstOrder FirstOrder.Language Cardinal
universe u v w

namespace JointFoundations.FND03

/-- FND03-C05-02. Only the categoricity implication uses countability. -/
theorem stability_and_categoricity {L : Language.{u,v}} (T : L.Theory)
    (hT : CompleteWithInfiniteModel T) :
    (Stable T ↔ ∀ {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)),
      ¬ HasOrderProperty T φ) ∧
    (∀ [Countable L.Symbols] (κ : Cardinal.{w}), ℵ₀ < κ →
      CategoricalIn T κ → OmegaStable T) := by
  refine ⟨stable_iff_noOrder hT, ?_⟩
  intro hL κ hκ hcat
  exact omegaStable_of_categorical T hT κ hκ hcat

end JointFoundations.FND03

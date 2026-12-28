import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stability

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03

def card_typesOver_of_noOrder_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory},
    (∀ {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)), ¬ HasOrderProperty_value T φ) →
    ∀ (M : Theory.ModelType.{u,v,max u v w} T) (A : Set M)
      (κ : Cardinal.{max u v w}), lift.{w} (tau_value L) ≤ κ → #A ≤ κ →
      ∀ m : ℕ, #(TypesOver L A m) ≤ κ ^ lift.{w} (tau_value L)

def stable_iff_noOrder_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory}, CompleteWithInfiniteModel_value T →
    (Stable_value T ↔ ∀ {m n : ℕ} (φ : L.Formula (Fin m ⊕ Fin n)),
      ¬ HasOrderProperty_value T φ)

end Specs.JointFoundations.FND03

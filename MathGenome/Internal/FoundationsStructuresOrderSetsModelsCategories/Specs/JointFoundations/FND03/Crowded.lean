import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Pair
import Mathlib.ModelTheory.Satisfiability

open FirstOrder FirstOrder.Language Cardinal
universe u v w z

namespace Specs.JointFoundations.FND03

def existsCrowded_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory), T.IsComplete → L.card ≤ ℵ₀ →
    (∃ M : Theory.ModelType.{u,v,w} T, Infinite M) →
    ∀ κ : Cardinal.{z}, ℵ₀ < κ →
      ∃ N : Theory.ModelType.{u,v,z} T, #N = κ ∧ IsCrowded_value L N

end Specs.JointFoundations.FND03

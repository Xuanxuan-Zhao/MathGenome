import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Extensions
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.EvalFO

open FirstOrder FirstOrder.Language JointFoundations.FND03
namespace Specs.JointFoundations.FND03
universe u v w

def esoEval_type : Prop :=
  ∀ (L : Language.{u,v}) [L.IsRelational] [Finite (Σ k, L.Relations k)]
    {d : ℕ} (s : Fin d ≃ (Σ k, L.Relations k)) (φ : EsoSentence L),
    ∃ T : Machine, polyTime_value T ∧ invariantClass_value s (accepts_value T) ∧
      ∃ c k : ℕ, ∀ {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
        {n : ℕ} (label : Fin n ≃ M),
        (accepts_value T (relationCode_value L s label) ↔ esoHolds_value M φ) ∧
        ∀ r, branch_value T (relationCode_value L s label) r →
          ∃ t ≤ c * (n+1)^k, halting_value T (r t)

end Specs.JointFoundations.FND03

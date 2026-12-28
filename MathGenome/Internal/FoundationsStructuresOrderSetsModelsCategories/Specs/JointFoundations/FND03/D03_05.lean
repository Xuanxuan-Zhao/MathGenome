import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Bundled
import Mathlib.SetTheory.Cardinal.Basic

open FirstOrder FirstOrder.Language Cardinal
universe u v
namespace Specs.JointFoundations.FND03

def vaughtNoTwo_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory), T.IsComplete →
    ∀ A B : Theory.ModelType.{u,v,max u v} T, #A = ℵ₀ → #B = ℵ₀ →
    ¬ Nonempty (A ≃[L] B) →
    ∃ C : Theory.ModelType.{u,v,max u v} T, #C = ℵ₀ ∧
      ¬ Nonempty (C ≃[L] A) ∧ ¬ Nonempty (C ≃[L] B)

end Specs.JointFoundations.FND03

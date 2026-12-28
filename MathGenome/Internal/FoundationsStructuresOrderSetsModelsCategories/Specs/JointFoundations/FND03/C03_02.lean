import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TypeSpace

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe u v

namespace Specs.JointFoundations.FND03

def omitMeagre_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory), T.IsSatisfiable →
    ∀ Q : ∀ n, Set (TypeSpace T n), (∀ n, IsMeagre (Q n)) →
      ∃ M : Theory.ModelType.{u,v,max u v} T, Countable M ∧
        ∀ n (a : Fin n → M), T.typeOf a ∉ Q n

def nonisolated_nowhereDense_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {n : ℕ} (p : TypeSpace T n),
    ¬ IsIsolatedType_value p → IsNowhereDense ({p} : Set (TypeSpace T n))

def omitNonisolated_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] (T : L.Theory), T.IsSatisfiable →
    ∀ Q : ∀ n, Set (TypeSpace T n), (∀ n, (Q n).Countable) →
      (∀ n, ∀ p ∈ Q n, ¬ IsIsolatedType_value p) →
      ∃ M : Theory.ModelType.{u,v,max u v} T, Countable M ∧
        ∀ n (a : Fin n → M), T.typeOf a ∉ Q n

end Specs.JointFoundations.FND03

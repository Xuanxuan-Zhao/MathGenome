import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SmallSat
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.C03_03
import Mathlib.ModelTheory.Bundled

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w z t
namespace Specs.JointFoundations.FND03

def smallTheories_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory), T.IsComplete → L.card ≤ ℵ₀ →
    (∃ M : Theory.ModelType.{u,v,t} T, Infinite M) →
    ((∀ n, Countable (TypeSpace T n)) ↔
      ∀ (M : Theory.ModelType.{u,v,w} T) (A : Set M), A.Finite → Countable (TypesOver L A 1)) ∧
    ((∀ n, Countable (TypeSpace T n)) ↔
      ∃ M : Theory.ModelType.{u,v,w} T, #M = ℵ₀ ∧ IsSaturated_value L M (ℵ₀ : Cardinal.{0})) ∧
    (∀ (M : Theory.ModelType.{u,v,w} T) (N : Theory.ModelType.{u,v,z} T),
      #M = ℵ₀ → #N = ℵ₀ → IsSaturated_value L M (ℵ₀ : Cardinal.{0}) → IsSaturated_value L N (ℵ₀ : Cardinal.{0}) →
      Nonempty (M ≃[L] N)) ∧
    ((∀ n, Countable (TypeSpace T n)) →
      ∃ M : Theory.ModelType.{u,v,max u v} T, #M = ℵ₀ ∧ IsPrimeModel_value T M ∧ IsAtomicModel_value T M)

def countableTypesDense_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {n : ℕ}, Countable (TypeSpace T n) →
    Dense {p : TypeSpace T n | IsIsolatedType_value p}

end Specs.JointFoundations.FND03

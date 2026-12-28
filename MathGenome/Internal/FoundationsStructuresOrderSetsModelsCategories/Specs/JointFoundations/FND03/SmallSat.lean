import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.BackForth
import Mathlib.ModelTheory.Bundled

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w z t
namespace Specs.JointFoundations.FND03

def smallSat_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory), T.IsComplete → L.card ≤ ℵ₀ →
    (∃ M : Theory.ModelType.{u,v,t} T, Infinite M) →
    ((∀ n, Countable (TypeSpace T n)) ↔
      ∀ (M : Theory.ModelType.{u,v,w} T) (A : Set M), A.Finite → Countable (TypesOver L A 1)) ∧
    ((∀ n, Countable (TypeSpace T n)) ↔
      ∃ M : Theory.ModelType.{u,v,w} T, #M = ℵ₀ ∧ IsSaturated_value L M (ℵ₀ : Cardinal.{0})) ∧
    (∀ (M : Theory.ModelType.{u,v,w} T) (N : Theory.ModelType.{u,v,z} T),
      #M = ℵ₀ → #N = ℵ₀ → IsSaturated_value L M (ℵ₀ : Cardinal.{0}) → IsSaturated_value L N (ℵ₀ : Cardinal.{0}) →
      Nonempty (M ≃[L] N))

end Specs.JointFoundations.FND03

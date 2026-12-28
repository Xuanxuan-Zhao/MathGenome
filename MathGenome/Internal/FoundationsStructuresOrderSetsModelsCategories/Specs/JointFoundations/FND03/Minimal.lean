import Mathlib.Data.Set.Card
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Pair
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Rank
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Acl

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe u v w
namespace Specs.JointFoundations.FND03

def uniformFiniteFibers_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory),
    (∀ (M N : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
      [L.Structure N] [Nonempty N] [N ⊨ T] (e : M ↪ₑ[L] N)
      (n m : ℕ) (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
      ¬ IsVaughtPair_value e δ b) →
    ∀ (n m : ℕ) (δ : L.Formula (Fin n ⊕ Fin m)), ∃ K : ℕ,
      ∀ (M : Type w) [L.Structure M] [Infinite M] [M ⊨ T] (b : Fin m → M),
        (formulaFiber δ b).Finite → (formulaFiber δ b).ncard ≤ K

def existsStronglyMinimal_type : Prop :=
  ∀ {L : Language.{u,v}} (T : L.Theory),
    (∀ (M N : Type w) [L.Structure M] [Nonempty M] [M ⊨ T]
      [L.Structure N] [Nonempty N] [N ⊨ T] (e : M ↪ₑ[L] N)
      (n m : ℕ) (δ : L.Formula (Fin n ⊕ Fin m)) (b : Fin m → M),
      ¬ IsVaughtPair_value e δ b) →
    ∀ (P : Type w) [L.Structure P] [Infinite P] [P ⊨ T],
      IsTotallyTranscendental_value L P →
      ∃ (n : ℕ) (δ : TupleFormula L (n + 1)) (c : Fin n → P), StronglyMinimal_value δ c

end Specs.JointFoundations.FND03

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TypeSpace

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe u v w z
namespace Specs.JointFoundations.FND03

def atomic_embedding_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} (_ : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] [Countable M]
    {N : Type z} [L.Structure N] [Nonempty N] [N ⊨ T],
    IsAtomicModel_value T M → Nonempty (M ↪ₑ[L] N)

def atomic_iso_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} (_ : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T] [Countable M]
    {N : Type z} [L.Structure N] [Nonempty N] [N ⊨ T] [Countable N],
    IsAtomicModel_value T M → IsAtomicModel_value T N → Nonempty (M ≃[L] N)

def atomic_dense_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} (_ : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T],
    IsAtomicModel_value T M → ∀ n : ℕ, Dense {p : TypeSpace T n | IsIsolatedType_value p}

end Specs.JointFoundations.FND03

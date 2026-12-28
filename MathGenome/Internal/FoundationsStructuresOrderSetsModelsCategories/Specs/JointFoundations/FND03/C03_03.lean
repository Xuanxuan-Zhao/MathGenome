import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TypeSpace

open FirstOrder FirstOrder.Language JointFoundations.FND03
universe u v w z
namespace Specs.JointFoundations.FND03

def isolated_atomic_prime_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] {T : L.Theory}, T.IsComplete →
    ((∀ n : ℕ, Dense {p : TypeSpace T n | IsIsolatedType_value p}) ↔
      ∃ M : Theory.ModelType.{u,v,max u v} T, Countable M ∧ IsAtomicModel_value T M) ∧
    ((∃ M : Theory.ModelType.{u,v,max u v} T, Countable M ∧ IsAtomicModel_value T M) ↔
      ∃ M : Theory.ModelType.{u,v,max u v} T, IsPrimeModel_value T M)

def prime_countable_atomic_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] {T : L.Theory} (_ : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T],
    IsPrimeModel_value T M → Countable M ∧ IsAtomicModel_value T M

def prime_iso_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] {T : L.Theory} (_ : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {N : Type z} [L.Structure N] [Nonempty N] [N ⊨ T],
    IsPrimeModel_value T M → IsPrimeModel_value T N → Nonempty (M ≃[L] N)

def prime_embedding_type : Prop :=
  ∀ {L : Language.{u,v}} [Countable L.Symbols] {T : L.Theory} (_ : T.IsComplete)
    {M : Type w} [L.Structure M] [Nonempty M] [M ⊨ T]
    {N : Type z} [L.Structure N] [Nonempty N] [N ⊨ T],
    IsPrimeModel_value T M → Nonempty (M ↪ₑ[L] N)

end Specs.JointFoundations.FND03

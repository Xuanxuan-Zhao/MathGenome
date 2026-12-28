import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Types

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal
universe u v w z t
open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def IsSaturated_realizeTuple_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {κ : Cardinal.{t}} (hM : IsSaturated_value L M κ)
    (A : Set M) (hA : lift.{t} (#A) < lift.{w} κ)
    (n : ℕ) (p : TypesOver L A n),
    ∃ a : Fin n → M, (namedTheory L A).typeOf a = p

def IsPartialElementary_forth_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}} (hN : IsSaturated_value L N κ)
    {A : Set M} {f : A → N} (hf : IsPartialElementary_value L A f)
    (hA : lift.{t} (#A) < lift.{w} κ) (x : M),
    ∃ g : ↥(insert x A) → N, IsPartialElementary_value L (insert x A) g ∧
      ∀ a : A, g ⟨a, Set.mem_insert_of_mem x a.property⟩ = f a

def IsPartialElementary_back_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}} (hM : IsSaturated_value L M κ)
    {A : Set M} {f : A → N} (hf : IsPartialElementary_value L A f)
    (hA : lift.{t} (#A) < lift.{w} κ) (y : N),
    ∃ (x : M) (g : ↥(insert x A) → N), IsPartialElementary_value L (insert x A) g ∧
      (∀ a : A, g ⟨a, Set.mem_insert_of_mem x a.property⟩ = f a) ∧ g ⟨x, Set.mem_insert x A⟩ = y

def IsPartialElementary_extendEquiv_type : Prop := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M] {N : Type z} [L.Structure N] [Nonempty N] {κ : Cardinal.{t}} (hM : IsSaturated_value L M κ) (hN : IsSaturated_value L N κ)
    (m : lift.{t} (#M) = lift.{w} κ) (n : lift.{t} (#N) = lift.{z} κ)
    {A : Set M} {f : A → N} (hf : IsPartialElementary_value L A f)
    (hA : lift.{t} (#A) < lift.{w} κ),
    ∃ e : M ≃[L] N, ∀ a : A, e a = f a

end Specs.JointFoundations.FND03

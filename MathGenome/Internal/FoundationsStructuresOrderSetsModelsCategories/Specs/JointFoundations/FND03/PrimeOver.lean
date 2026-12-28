import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PrimeConstruction

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03 Set
universe u v w z t
namespace Specs.JointFoundations.FND03

def constructedPrimeAtomic_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) (S : L.ElementarySubstructure M) (I : Type t)
    (r : I → I → Prop) [IsWellOrder I r] (a : I → M)
    (hA : A ⊆ (S : Set M)),
    (S : Set M) = A ∪ range a →
    (∀ i, IsIsolatedType_value (tupleTypeOver_value L
      (A ∪ a '' {j | r j i}) (fun _ : Fin 1 => a i))) →
    (∀ (N : Type z) [L.Structure N] [Nonempty N] (f : A → N),
      IsPartialElementary_value L A f →
      ∃ e : S ↪ₑ[L] N, ∀ x : A, e (inclusion hA x) = f x) ∧
    (∀ n (b : Fin n → S), IsIsolatedType_value (tupleTypeOver_value L A (Subtype.val ∘ b)))

def existsPrimeAtomic_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M],
    L.card ≤ ℵ₀ → IsTotallyTranscendental_value L M → ∀ A : Set M,
    ∃ (S : L.ElementarySubstructure M) (hA : A ⊆ (S : Set M)), #S ≤ #A + ℵ₀ ∧
    (∀ (N : Type z) [L.Structure N] [Nonempty N] (f : A → N),
      IsPartialElementary_value L A f →
      ∃ e : S ↪ₑ[L] N, ∀ x : A, e (inclusion hA x) = f x) ∧
    (∀ n (b : Fin n → S), IsIsolatedType_value (tupleTypeOver_value L A (Subtype.val ∘ b)))

def primeOverAtomic_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M],
    L.card ≤ ℵ₀ → IsTotallyTranscendental_value L M → ∀ (A : Set M)
    (P : Type z) [L.Structure P] [Nonempty P] (g : A → P),
    (∀ (N : Type w) [L.Structure N] [Nonempty N] (f : A → N),
      IsPartialElementary_value L A f →
      ∃ e : P ↪ₑ[L] N, ∀ x : A, e (g x) = f x) →
    ∀ n (b : Fin n → P), IsIsolatedType_value (tupleTypeOver_value L (range g) b)

end Specs.JointFoundations.FND03

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Dim
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PrimeOver
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Pair

open FirstOrder FirstOrder.Language Cardinal Set
universe u v w z
namespace JointFoundations.FND03
variable {L : Language.{u,v}} {N : Type w} [L.Structure N]

/-- A chain with exactly k strict inclusions, indexed from its bottom. -/
def ElementarySteps (M : L.ElementarySubstructure N) :
    ℕ → L.ElementarySubstructure N → Prop
  | 0, S => S = M
  | k+1, S => ∃ P, ElementarySteps M k P ∧ P < S
end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def genericNonisolated_type : Prop :=
  ∀ {L : Language.{u,v}} {N : Type w} [L.Structure N] [Nonempty N]
  {n : ℕ} (δ : TupleFormula L (n+1)) (b : Fin n → N) (M : L.ElementarySubstructure N),
  StronglyMinimal_value δ b → range b ⊆ (M : Set N) →
  ∀ (A : Set N), (M : Set N) ⊆ A → ∀ x ∈ unarySolutions δ b, x ∉ acl_value L A →
    ¬ IsIsolatedType_value (tupleTypeOver_value L A (fun _ : Fin 1 => x))

/-- Compute the basis of the prime extension in the ambient model,
using the absolute algebraic closure on its subsets. -/
def primePrefix_type : Prop :=
  ∀ {L : Language.{u,v}} {N : Type w} [L.Structure N] [Nonempty N]
  {n : ℕ} (δ : TupleFormula L (n+1)) (b : Fin n → N) (M : L.ElementarySubstructure N),
  L.card ≤ ℵ₀ → IsTotallyTranscendental_value L N →
  StronglyMinimal_value δ b → range b ⊆ (M : Set N) →
  ∀ I : Set N, I ⊆ unarySolutions δ b →
    ClIndependent_value (fun X => acl_value L (X ∪ (M : Set N)) ∩ unarySolutions δ b) I →
    let A := I ∪ (M : Set N)
    ∃ (P : L.ElementarySubstructure N) (hA : A ⊆ (P : Set N)), #P ≤ #A + ℵ₀ ∧
      (∀ (Q : Type z) [L.Structure Q] [Nonempty Q] (f : A → Q),
        IsPartialElementary_value L A f →
        ∃ e : P ↪ₑ[L] Q, ∀ x : A, e (inclusion hA x) = f x) ∧
      (∀ k (a : Fin k → P), IsIsolatedType_value (tupleTypeOver_value L A (Subtype.val ∘ a))) ∧
      let D := unarySolutions δ b ∩ (P : Set N)
      ClBasis_value (fun X => acl_value L (X ∪ (M : Set N)) ∩ D) D I

def dimChain_type : Prop :=
  ∀ {L : Language.{u,v}} {N : Type w} [L.Structure N] [Nonempty N]
  {n : ℕ} (δ : TupleFormula L (n+1)) (b : Fin n → N) (M : L.ElementarySubstructure N),
  L.card ≤ ℵ₀ → IsTotallyTranscendental_value L N →
  (∀ (S T : L.ElementarySubstructure N) (e : S ↪ₑ[L] T)
    (i j : ℕ) (φ : L.Formula (Fin i ⊕ Fin j)) (a : Fin j → S), ¬ IsVaughtPair_value e φ a) →
  range b ⊆ (M : Set N) → ∀ r : ℕ, HasDim_value δ b r →
  ∃ d : ℕ, HasDimOver_value δ b (M : Set N) d ∧
    IsGreatest {k | ElementarySteps M k ⊤} d
end Specs.JointFoundations.FND03

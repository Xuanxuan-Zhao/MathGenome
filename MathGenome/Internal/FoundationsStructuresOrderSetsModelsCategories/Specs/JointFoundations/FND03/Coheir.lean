import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fork

open FirstOrder FirstOrder.Language Cardinal
universe u v w t i

namespace JointFoundations.FND03

def FinitelySatisfiedIn {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {α : Type t}
    (q : (namedTheory L (Set.univ : Set M)).CompleteType α) : Prop :=
  ∀ d : Finset (L[[(Set.univ : Set M)]][[α]].Sentence), (↑d ⊆ q.toTheory) →
    ∃ a : α → A, ∀ σ ∈ d, σ ∈ (namedTheory L (Set.univ : Set M)).typeOf
      (fun j => (a j).val)

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def exists_coheir_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (S : L.ElementarySubstructure M) {α : Type t}
    (p : (namedTheory L (S : Set M)).CompleteType α),
    ∃ q : GlobalType_value L M α, restrictParameters (Set.subset_univ (S : Set M)) q = p ∧
      FinitelySatisfiedIn (S : Set M) q

def coheir_nonforking_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {α : Type t} {q : (namedTheory L (Set.univ : Set M)).CompleteType α},
    FinitelySatisfiedIn A q → ∀ κ : Cardinal.{w}, ¬ TypeForksOver_value L κ A q

def coheir_invariant_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {α : Type t} {q : (namedTheory L (Set.univ : Set M)).CompleteType α},
    FinitelySatisfiedIn A q → ∀ {n : ℕ} (φ : L.Formula (α ⊕ Fin n)) (b c : Fin n → M),
    (namedTheory L A).typeOf b = (namedTheory L A).typeOf c →
    (instanceSentence_value φ (fun j => (⟨b j, Set.mem_univ _⟩ : (Set.univ : Set M))) ∈ q ↔
     instanceSentence_value φ (fun j => (⟨c j, Set.mem_univ _⟩ : (Set.univ : Set M))) ∈ q)

def coheir_indiscernible_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {α : Type t} {q : (namedTheory L (Set.univ : Set M)).CompleteType α},
    FinitelySatisfiedIn A q → ∀ {I : Type i} [LinearOrder I] (s : I → α → M),
    (∀ j, (namedTheory L (A ∪ ⋃ k < j, Set.range (s k))).typeOf (s j) =
      restrictParameters (Set.subset_univ _) q) → IsIndiscernibleOver_value L A s

end Specs.JointFoundations.FND03

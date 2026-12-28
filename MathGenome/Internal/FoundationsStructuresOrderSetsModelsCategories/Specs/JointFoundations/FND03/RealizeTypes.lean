import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Types

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open JointFoundations.FND03
universe u v w z t r
namespace Specs.JointFoundations.FND03

def realizeFamily_type : Prop :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    {ι : Type r} (A : ι → Set M) (α : ι → Type t)
    (s : ∀ i, Set (L[[A i]].Formula (α i))),
    (∀ i, IsPartialTypeOver_value L (A i) (s i)) →
    ∃ (N : Type (max u v w t r)) (_ : L.Structure N) (_ : Nonempty N)
      (e : M ↪ₑ[L] N) (a : ∀ i, α i → N), ∀ i,
        letI := constantsOn.structure (fun b : A i => e b.val)
        ∀ φ ∈ s i, φ.Realize (a i)

def extensionTupleType_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
    (A : Set M) {α : Type t} (a : α → N),
    ∃ p : (namedTheory L A).CompleteType α,
      letI := constantsOn.structure (fun b : A => e b.val)
      ∀ φ : L[[A]].Formula α, Formula.equivSentence φ ∈ p ↔ φ.Realize a

def extendPartialType_type : Prop :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    {A B : Set M} (h : A ⊆ B) {α : Type t} (s : Set (L[[A]].Formula α)),
    IsPartialTypeOver_value L A s →
    ∃ q : (namedTheory L B).CompleteType α,
      ∀ φ ∈ s, Formula.equivSentence φ ∈ restrictParameters h q

def restrictType_surjective_type : Prop :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M]
    {A B : Set M} (h : A ⊆ B) (α : Type t),
    Function.Surjective (restrictParameters (L := L) (α := α) h)

end Specs.JointFoundations.FND03

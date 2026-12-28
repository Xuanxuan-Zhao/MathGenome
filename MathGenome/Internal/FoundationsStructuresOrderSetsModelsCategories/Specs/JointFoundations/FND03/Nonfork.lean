import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fork

open FirstOrder FirstOrder.Language Cardinal JointFoundations.FND03
universe u v w t z
namespace Specs.JointFoundations.FND03

def independent_finite_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} {A B : Set M} {α : Type t} {a : α → M},
    IndependentOver_value L κ A a B ↔
    ∀ (n : ℕ) (j : Fin n → α) (D : Set M), D.Finite → D ⊆ B →
      IndependentOver_value L κ A (a ∘ j) D

def independent_mono_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} {A B D : Set M} {α : Type t} {a : α → M},
    IndependentOver_value L κ A a B → D ⊆ B →
    ∀ {β : Type z} (j : β → α), IndependentOver_value L κ A (a ∘ j) D

def independent_base_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} {A B D : Set M} {α : Type t} {a : α → M},
    IndependentOver_value L κ A a B → A ⊆ D → D ⊆ A ∪ B →
    IndependentOver_value L κ D a B

def independent_map_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} {A B : Set M} {α : Type t} {a : α → M} (e : M ≃[L] M),
    IndependentOver_value L κ A a B ↔ IndependentOver_value L κ (e '' A) (e ∘ a) (e '' B)

-- Every finite conjunction escapes each finite union of dividing instances.
def complete_nonforking_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} {A B C : Set M} {α : Type t} (h : B ⊆ C)
    (s : Set (L[[B]].Formula α)),
    (∀ (F : Finset s) (d : ℕ) (m : Fin d → ℕ) (ψ : ∀ i, L.Formula (α ⊕ Fin (m i)))
      (c : ∀ i, Fin (m i) → M), (∀ i, DividesOver_value L κ A (ψ i) (c i)) →
      ∃ a : α → M, (∀ φ ∈ F, φ.val.Realize a) ∧ ∀ i, ¬ (ψ i).Realize (Sum.elim a (c i))) →
    ∃ q : (namedTheory L C).CompleteType α,
      (∀ φ ∈ s, Formula.equivSentence φ ∈ restrictParameters h q) ∧ ¬ TypeForksOver_value L κ A q

def extend_nonforking_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} {A B C : Set M} {α : Type t} (h : B ⊆ C)
    (p : (namedTheory L B).CompleteType α), ¬ TypeForksOver_value L κ A p →
    ∃ q : (namedTheory L C).CompleteType α, restrictParameters h q = p ∧ ¬ TypeForksOver_value L κ A q

def independent_extension_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {κ : Cardinal.{w}} {A B C : Set M} {α : Type t} {a : α → M},
    IsSaturated_value L M κ → #(A ∪ (B ∪ C) : Set M) < κ →
    lift.{w} (#α) < lift.{t} κ → IndependentOver_value L κ A a B →
    ∃ b : α → M, (namedTheory L (A ∪ B)).typeOf b = (namedTheory L (A ∪ B)).typeOf a ∧
      IndependentOver_value L κ A b (B ∪ C)

end Specs.JointFoundations.FND03

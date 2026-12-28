import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.ElementarySubstructures
import Mathlib.ModelTheory.Encoding

open FirstOrder FirstOrder.Language
universe u v w w'

/-- An element is uniquely defined over A exactly when its singleton is definable. -/
def JointFoundations.FND03.dcl (L : Language.{u,v}) {M : Type w} [L.Structure M]
    (A : Set M) : Set M := {x | A.Definable₁ L {x}}

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def naming_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    (A : Set M) {n : ℕ} (S : Set (Fin n → M)),
    A.Definable L S ↔ (∅ : Set M).Definable L[[A]] S

def dclClosure_type : Prop :=
  ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M),
    A ⊆ dcl L A ∧ (∀ B : Set M, A ⊆ B → dcl L A ⊆ dcl L B) ∧
    dcl L (dcl L A) = dcl L A ∧
    ∀ x : M, x ∈ dcl L A ↔ ∃ s : Finset M, ↑s ⊆ A ∧ x ∈ dcl L (s : Set M)

def invariant_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} {n : ℕ} {S : Set (Fin n → M)}, A.Definable L S →
    ∀ e : M ≃[L] M, (∀ x ∈ A, e x = x) → ∀ a, e ∘ a ∈ S ↔ a ∈ S

def dclFixed_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {A : Set M} (e : M ≃[L] M), (∀ x ∈ A, e x = x) → ∀ x ∈ dcl L A, e x = x

def dclElementary_type : Prop :=
  ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M] [Nonempty M]
    {N : Type w'} [L.Structure N] [Nonempty N] (f : M ↪ₑ[L] N) (A : Set M),
    dcl L (f '' A) = f '' dcl L A

def invariantNonconverse_type : Prop :=
  ∃ S : Set (Fin 1 → ℕ), (∀ e : ℕ ≃[constantsOn ℕ] ℕ, ∀ a, e ∘ a ∈ S ↔ a ∈ S) ∧
    ¬ (∅ : Set ℕ).Definable (constantsOn ℕ) S

end Specs.JointFoundations.FND03

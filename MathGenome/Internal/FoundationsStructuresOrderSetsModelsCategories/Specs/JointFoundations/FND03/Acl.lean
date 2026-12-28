import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Syntax

open FirstOrder FirstOrder.Language
universe u v w

namespace JointFoundations.FND03

/-- Coordinate zero is the object variable, followed by the parameter tuple. -/
def unarySolutions {L : Language.{u,v}} {M : Type w} [L.Structure M]
    {n : ℕ} (φ : TupleFormula L (n + 1)) (b : Fin n → M) : Set M :=
  {x | φ.Realize (Fin.cons x b)}

end JointFoundations.FND03

open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def acl_type := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M],
  Set M → Set M

def acl_value : acl_type.{u,v,w} :=
  fun L {M} _ _ A => {x | ∃ (n : ℕ) (φ : TupleFormula L (n + 1)) (b : Fin n → M),
    Set.range b ⊆ A ∧ x ∈ unarySolutions φ b ∧ (unarySolutions φ b).Finite}

def StronglyMinimal_type := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
  [Nonempty M] {n : ℕ}, TupleFormula L (n + 1) → (Fin n → M) → Prop

/-- The extension universe accommodates both the language and the base.
The two sides of each cut are computed inside the transported locus. -/
def StronglyMinimal_value : StronglyMinimal_type.{u,v,w} :=
  fun {L} {M} _ _ {_} δ c =>
    (unarySolutions δ c).Infinite ∧
    ∀ (N : Type (max u v w)) [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N)
      (k : ℕ) (ψ : TupleFormula L (k + 1)) (d : Fin k → N),
      (unarySolutions δ (e ∘ c) ∩ unarySolutions ψ d).Finite ∨
      (unarySolutions δ (e ∘ c) \ unarySolutions ψ d).Finite

def ClIndependent_type := ∀ {α : Type w}, (Set α → Set α) → Set α → Prop

def ClIndependent_value : ClIndependent_type.{w} :=
  fun cl I => ∀ x ∈ I, x ∉ cl (I \ {x})

def ClBasis_type := ∀ {α : Type w}, (Set α → Set α) → Set α → Set α → Prop

/-- A basis of the ground set D for the given closure. -/
def ClBasis_value : ClBasis_type.{w} :=
  fun cl D B => B ⊆ D ∧ ClIndependent_value cl B ∧ D ⊆ cl B

end Specs.JointFoundations.FND03

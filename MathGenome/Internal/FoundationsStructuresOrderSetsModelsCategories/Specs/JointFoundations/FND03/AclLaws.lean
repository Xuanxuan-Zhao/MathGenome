import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Acl

open FirstOrder FirstOrder.Language Cardinal
universe u v w z
open JointFoundations.FND03
namespace Specs.JointFoundations.FND03

def subset_acl_type : Prop := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M),
    A ⊆ acl_value L A

def acl_mono_type : Prop := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M],
    Monotone (acl_value L (M := M))

def acl_finite_character_type : Prop := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M) (x : M),
    x ∈ acl_value L A ↔ ∃ B : Set M, B.Finite ∧ B ⊆ A ∧ x ∈ acl_value L B

def acl_idem_type : Prop := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M),
    acl_value L (acl_value L A) = acl_value L A

def card_acl_le_type : Prop := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] (A : Set M),
    lift.{max u v} #(acl_value L A) ≤ lift.{max u v} #A + max ℵ₀ (lift.{w} L.card)

def finiteSolutions_image_type : Prop := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] 
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N) 
    {n : ℕ} (φ : TupleFormula L (n+1)) (b : Fin n → M),
    (unarySolutions φ b).Finite → e '' unarySolutions φ b = unarySolutions φ (e ∘ b)

def acl_image_type : Prop := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] 
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N) (A : Set M),
    acl_value L (e '' A) = e '' acl_value L A

def acl_subset_range_type : Prop := ∀ (L : Language.{u,v}) {M : Type w} [L.Structure M] [Nonempty M] 
    {N : Type z} [L.Structure N] [Nonempty N] (e : M ↪ₑ[L] N) (A : Set N),
    A ⊆ Set.range e → acl_value L A ⊆ Set.range e

end Specs.JointFoundations.FND03

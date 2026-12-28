import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Acl
import Mathlib.SetTheory.Cardinal.Basic

open FirstOrder JointFoundations.FND03
universe u v w

namespace Specs.JointFoundations.FND03

def HasDimOver_type := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
  [Nonempty M] {n : ℕ}, TupleFormula L (n + 1) → (Fin n → M) → Set M → Cardinal.{w} → Prop

def HasDimOver_value : HasDimOver_type.{u,v,w} :=
  fun {L} {M} _ _ {_} δ b C κ =>
    StronglyMinimal_value δ b ∧ Set.range b ⊆ C ∧
    ∃ B : Set M, ClBasis_value (fun X => acl_value L (X ∪ C) ∩ unarySolutions δ b)
      (unarySolutions δ b) B ∧ Cardinal.mk B = κ

def HasDim_type := ∀ {L : Language.{u,v}} {M : Type w} [L.Structure M]
  [Nonempty M] {n : ℕ}, TupleFormula L (n + 1) → (Fin n → M) → Cardinal.{w} → Prop

def HasDim_value : HasDim_type.{u,v,w} :=
  fun {_} {_} _ _ {_} δ b κ => HasDimOver_value δ b (Set.range b) κ

end Specs.JointFoundations.FND03

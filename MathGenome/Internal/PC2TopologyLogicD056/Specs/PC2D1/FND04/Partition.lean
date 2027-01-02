import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Sequents

namespace PC2D1.FND04.Partition
open FirstOrder PC2D1.FND04.FOL PC2D1.FND04.Sequents
universe u v

/-- The arity is part of a predicate letter, including at arity zero. -/
abbrev SignedPredicate (L : Language.{u,v}) := (Σ n, L.Relations n) × Sign

variable {L : Language.{u,v}}

def reverseSigns (S : Set (SignedPredicate L)) : Set (SignedPredicate L) :=
  {p | (p.1, p.2.flip) ∈ S}

/-- Predicate occurrences viewed from a positive root. -/
def V : Pure L → Set (SignedPredicate L)
  | .atom r _ => {(⟨_, r⟩, .pos)}
  | .equal h _ _ => nomatch h
  | .bot => ∅
  | .conj A B | .disj A B => V A ∪ V B
  | .imp A B => reverseSigns (V A) ∪ V B
  | .all _ A | .ex _ A => V A

def contextV (Γ : Context L) : Set (SignedPredicate L) :=
  {p | ∃ A ∈ Γ, p ∈ V A}

def U (Γ Δ : Context L) := contextV Γ ∪ reverseSigns (contextV Δ)

def F (Γ Δ : Context L) := params Γ ∪ params Δ

def Shared (Γ₁ Δ₁ Γ₂ Δ₂ : Context L) (I : Pure L) : Prop :=
  V I ⊆ U Γ₁ Δ₁ ∩ reverseSigns (U Γ₂ Δ₂) ∧ I.fv ⊆ F Γ₁ Δ₁ ∩ F Γ₂ Δ₂

variable [DecidableEq (Pure L)]

/-- The two context pairs may overlap on either side. -/
def LKPartition (Γ Δ Γ₁ Δ₁ Γ₂ Δ₂ : Context L) : Prop :=
  Γ = Γ₁ ∪ Γ₂ ∧ Δ = Δ₁ ∪ Δ₂

/-- The LJ target belongs entirely to the second pair. -/
def LJPartition (Γ : Context L) (C : Pure L) (Γ₁ Γ₂ : Context L) : Prop :=
  LKPartition Γ {C} Γ₁ ∅ Γ₂ {C}

/-- Provability allows cuts. The relational restriction includes arity zero. -/
def LKInterpolant [L.IsRelational] (Γ₁ Δ₁ Γ₂ Δ₂ : Context L) (I : Pure L) : Prop :=
  Nonempty (LK true Γ₁ (insert I Δ₁)) ∧ Nonempty (LK true (insert I Γ₂) Δ₂) ∧
    Shared Γ₁ Δ₁ Γ₂ Δ₂ I

def LJInterpolant [L.IsRelational] (Γ₁ Γ₂ : Context L) (C I : Pure L) : Prop :=
  Nonempty (LJ true Γ₁ I) ∧ Nonempty (LJ true (insert I Γ₂) C) ∧
    Shared Γ₁ ∅ Γ₂ {C} I

namespace Expected
def SignedPredicateType := Language.{u,v} → Type v
def reverseSignsType := {L : Language.{u,v}} → Set (SignedPredicate L) → Set (SignedPredicate L)
def VType := {L : Language.{u,v}} → Pure L → Set (SignedPredicate L)
def contextVType := {L : Language.{u,v}} → Context L → Set (SignedPredicate L)
def UType := {L : Language.{u,v}} → Context L → Context L → Set (SignedPredicate L)
def FType := {L : Language.{u,v}} → Context L → Context L → Finset Nat
def SharedType := {L : Language.{u,v}} → Context L → Context L → Context L → Context L → Pure L → Prop
def LKPartitionType := {L : Language.{u,v}} → [DecidableEq (Pure L)] →
  Context L → Context L → Context L → Context L → Context L → Context L → Prop
def LJPartitionType := {L : Language.{u,v}} → [DecidableEq (Pure L)] →
  Context L → Pure L → Context L → Context L → Prop
def LKInterpolantType := {L : Language.{u,v}} → [DecidableEq (Pure L)] → [L.IsRelational] →
  Context L → Context L → Context L → Context L → Pure L → Prop
def LJInterpolantType := {L : Language.{u,v}} → [DecidableEq (Pure L)] → [L.IsRelational] →
  Context L → Context L → Pure L → Pure L → Prop
end Expected
end PC2D1.FND04.Partition

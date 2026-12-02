import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.ChainSaturation

/-! Independent specifications for the intersection assertions of SA04. -/

namespace TopicsUA.CSP.Strong.ChainIntersectionSpec

open UniversalAlgebra
open OperationIdentitiesSpec (signature)
open StepsSpec

universe u

/-- The intersection over the dividing labels of a chain, with the universal
congruence for a chain without a dividing step. -/
def dividingMeet {n : ℕ} {A : Type u} [Finite A]
    {M : Algebra (signature n) A} {B E : Set A} (chain : Chain M () B E) :
    Congruence M :=
  sInf {η | ∃ i : Fin chain.length, chain.label i = .D η}

def simultaneousMeetsStrong : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}
    {B C G : Set A} {hB : IsSubuniverse M B},
    isStrong M () B → isStrong M () C → (B ∩ C).Nonempty →
    simultaneous () hB G → (G ∩ C).Nonempty

def intersectionDividingImage : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}
    {B C : Set A} (b : Chain M () B Set.univ) (c : Chain M () C Set.univ)
    {δ : Congruence M}, divides () δ B → (B ∩ C).Nonempty →
      quotientImage δ (B ∩ C) = quotientImage δ B ∨
        (∃ q : Quotient δ.toSetoid, quotientImage δ (B ∩ C) = {q}) ∧
          dividingMeet b ⊓ dividingMeet c ≤ δ

def restrictStrongStep : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}
    {B C D : Set A} {T : StepType M},
    isStrong M () B → isStrong M () D → isStep () T C B →
      C ∩ D = ∅ ∨ isWeakStep () T (C ∩ D) (B ∩ D)

def strongIntersection : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}
    {B D : Set A}, isStrong M () B → isStrong M () D → (B ∩ D).Nonempty →
      isStrongIn M () (B ∩ D) B ∧ isStrongIn M () (B ∩ D) D

end TopicsUA.CSP.Strong.ChainIntersectionSpec

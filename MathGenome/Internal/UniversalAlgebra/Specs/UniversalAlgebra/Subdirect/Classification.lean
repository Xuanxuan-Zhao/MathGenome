import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Coordinates

universe s u v w

namespace UniversalAlgebra.SubdirectClassificationSpec

open ProductSpec HomomorphismSpec SubdirectCoordinatesSpec

attribute [local instance] CongruenceLatticeSpec.latticeValue

set_option linter.checkUnivs false

def BinaryProductType :=
  ∀ {S : Signature.{s}} {B : Type u} {C : Type v},
    Algebra S B → Algebra S C → Algebra S (B × C)

def binaryProductValue : BinaryProductType.{s, u, v} :=
  fun M N => ⟨fun σ a => (M.op σ (fun j => (a j).1), N.op σ (fun j => (a j).2))⟩

def AlgebraPredicateType :=
  ∀ {S : Signature.{s}} {A : Type u} [Nonempty A], Algebra S A → Prop

def subdirectlyIrreducibleValue : AlgebraPredicateType.{s, u} :=
  fun {S} {A} _ M =>
    Nontrivial A ∧
      ∀ {I : Type u} {B : I → Type u} (N : ∀ i, Algebra S (B i))
        (f : Hom M (algebraValue N)), isSubdirectEmbeddingValue f →
        ∃ i, ∃ e : AlgIso M (N i), isoHomValue e = compValue (projectionValue N i) f

def simpleValue : AlgebraPredicateType.{s, u} :=
  fun {_} {A} _ M => Nontrivial A ∧ ∀ θ : Congruence M, θ = ⊥ ∨ θ = ⊤

def directlyIndecomposableValue : AlgebraPredicateType.{s, u} :=
  fun {S} {A} _ M =>
    Nontrivial A ∧
      ∀ {B C : Type u} [Nontrivial B] [Nontrivial C] (N : Algebra S B) (P : Algebra S C),
        ¬Nonempty (AlgIso M (binaryProductValue N P))

def CongruencePredicateType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A}, Congruence M → Prop

def completelyMeetIrreducibleValue : CongruencePredicateType.{s, u} :=
  fun θ => ∀ T : Set (Congruence _), sInf T = θ → θ ∈ T

def monolithValue : CongruencePredicateType.{s, u} :=
  fun θ => IsLeast {φ | φ ≠ ⊥} θ

def CompletelyMeetIrreducibleIInf : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M),
    completelyMeetIrreducibleValue θ ↔
      ∀ {I : Type u} (f : I → Congruence M), (⨅ i, f i) = θ → ∃ i, f i = θ

def CompletelyMeetIrreducibleIndexed : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {θ : Congruence M}
    (_ : completelyMeetIrreducibleValue θ) {I : Sort w} (f : I → Congruence M),
    (⨅ i, f i) = θ → ∃ i, f i = θ

def MonolithIff : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (θ : Congruence M),
    monolithValue θ ↔ θ = sInf {φ | φ ≠ ⊥} ∧ θ ≠ ⊥

def SubdirectlyIrreducibleCoordinate : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Nonempty A]
    (_ : subdirectlyIrreducibleValue M) {I : Type w} {B : I → Type v}
    (N : ∀ i, Algebra S (B i)) (f : Hom M (algebraValue N)), isSubdirectEmbeddingValue f →
    ∃ i, ∃ e : AlgIso M (N i), isoHomValue e = compValue (projectionValue N i) f

def DirectlyIndecomposableNoProduct : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Nonempty A]
    (_ : directlyIndecomposableValue M) {B : Type v} {C : Type w} [Nontrivial B]
    [Nontrivial C] (N : Algebra S B) (P : Algebra S C),
    ¬Nonempty (AlgIso M (binaryProductValue N P))

end UniversalAlgebra.SubdirectClassificationSpec

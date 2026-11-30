import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Homomorphisms
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.TermSyntax

universe s u x j

namespace UniversalAlgebra

set_option linter.checkUnivs false

namespace SubuniverseSpec

def IsSubuniverseType :=
  ∀ {S : Signature.{s}} {A : Type u}, Algebra S A → Set A → Prop

def isSubuniverseValue : IsSubuniverseType.{s, u} :=
  fun {S A} M U =>
    ∀ (σ : S.Symbol) (a : Fin (S.arity σ) → A),
      (∀ i, a i ∈ U) → M.op σ a ∈ U

end SubuniverseSpec

/-- The subsets closed under every operation of `M`, including constants. -/
abbrev Subuniverse {S : Signature.{s}} {A : Type u} (M : Algebra S A) :=
  {U : Set A // SubuniverseSpec.isSubuniverseValue M U}

/-- A subalgebra is a subuniverse with an inhabited carrier. -/
abbrev Subalgebra {S : Signature.{s}} {A : Type u} (M : Algebra S A) :=
  {U : Subuniverse M // U.val.Nonempty}

namespace SubuniverseSpec

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U : Set A}

def OfSetType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (U : Set A),
    isSubuniverseValue M U → Subuniverse M

def ofSetValue : OfSetType.{s, u} := fun U h => ⟨U, h⟩

def OfSubuniverseType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (U : Subuniverse M),
    U.val.Nonempty → Subalgebra M

def ofSubuniverseValue : OfSubuniverseType.{s, u} := fun U h => ⟨U, h⟩

def RestrictedAlgebraType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U : Set A},
    isSubuniverseValue M U → Algebra S U

def restrictedAlgebraValue : RestrictedAlgebraType.{s, u} :=
  fun {_ _ M _} h =>
    ⟨fun σ a => ⟨M.op σ (fun i => (a i).val), h σ _ (fun i => (a i).property)⟩⟩

def InclusionType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U : Set A}
    (h : isSubuniverseValue M U), Hom (restrictedAlgebraValue h) M

def inclusionValue : InclusionType.{s, u} :=
  fun _ => ⟨Subtype.val, fun _ _ => rfl⟩

def ToNonemptyAlgType :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A},
    Subalgebra M → NonemptyAlg.{s, u} S

def toNonemptyAlgValue : ToNonemptyAlgType.{s, u} :=
  fun U => ⟨⟨U.val.val, restrictedAlgebraValue U.val.property⟩, by
    obtain ⟨a, ha⟩ := U.property
    exact ⟨⟨a, ha⟩⟩⟩

def SInterClosed : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} (F : Set (Set A)),
    (∀ U ∈ F, isSubuniverseValue M U) → isSubuniverseValue M (⋂₀ F)

def IInterClosed : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {ι : Sort j} (U : ι → Set A),
    (∀ i, isSubuniverseValue M (U i)) → isSubuniverseValue M (⋂ i, U i)

def SInterEmpty : Prop :=
  ∀ {A : Type u}, ⋂₀ (∅ : Set (Set A)) = Set.univ

def EvalMem : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U : Set A} {X : Type x},
    isSubuniverseValue M U → (t : Term S X) → (v : X → A) →
    (∀ i, v i ∈ U) → TermSyntaxSpec.evalValue M v t ∈ U

def EvalMemOfSupport : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U : Set A} {X : Type x},
    isSubuniverseValue M U → (t : Term S X) → (v : X → A) →
    (∀ i ∈ TermSyntaxSpec.supportValue t, v i ∈ U) → TermSyntaxSpec.evalValue M v t ∈ U

def EvalClosedMem : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U : Set A} {X : Type x},
    isSubuniverseValue M U → (t : Term S X) → TermSyntaxSpec.isClosedValue t →
    (v : X → A) → TermSyntaxSpec.evalValue M v t ∈ U

def IffFiniteTermClosed : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U : Set A},
    isSubuniverseValue M U ↔
      ∀ (n : Nat) (t : Term S (Fin n)) (v : Fin n → A),
        (∀ i, v i ∈ U) → TermSyntaxSpec.evalValue M v t ∈ U

def NullaryMem : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U : Set A},
    isSubuniverseValue M U → (σ : S.Symbol) → (hσ : S.arity σ = 0) →
    M.op σ (fun i => Fin.elim0 (Fin.cast hσ i)) ∈ U

def NonemptyOfNullary : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {U : Set A},
    isSubuniverseValue M U → (∃ σ, S.arity σ = 0) → U.Nonempty

def EmptyIffNoNullaries : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A),
    isSubuniverseValue M ∅ ↔ ∀ σ : S.Symbol, S.arity σ ≠ 0

end SubuniverseSpec
end UniversalAlgebra

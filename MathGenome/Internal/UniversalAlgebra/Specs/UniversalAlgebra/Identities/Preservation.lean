import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.Semantics
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Products

universe s x u v w

namespace UniversalAlgebra.IdentityPreservationSpec

open IdentitySemanticsSpec (satisfiesIdentityValue)

/-- An onto homomorphism transports each identity to its codomain. -/
def SatisfiesIdentityOfSurjective : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} {p q : Term S X}
    (h : Hom M N), Function.Surjective h →
      satisfiesIdentityValue M p q → satisfiesIdentityValue N p q

/-- An embedding, in particular the inclusion of a subalgebra, reflects identities. -/
def SatisfiesIdentityOfEmbedding : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} {p q : Term S X},
    HomomorphismSpec.embeddingValue M N →
      satisfiesIdentityValue N p q → satisfiesIdentityValue M p q

/-- Isomorphic algebras satisfy the same identities. -/
def SatisfiesIdentityIffOfIso : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} {p q : Term S X},
    AlgIso M N → (satisfiesIdentityValue M p q ↔ satisfiesIdentityValue N p q)

/-- A set-indexed product satisfies each identity common to its factors. -/
def SatisfiesIdentityPi : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {I : Type w} {A : I → Type u}
    (M : ∀ i, Algebra S (A i)) {p q : Term S X},
    (∀ i, satisfiesIdentityValue (M i) p q) →
      satisfiesIdentityValue (ProductSpec.algebraValue M) p q

/-- The empty product has one element and satisfies every identity. -/
def EmptyProduct : Prop :=
  ∀ {S : Signature.{s}} {I : Type w} [IsEmpty I] {A : I → Type u}
    (M : ∀ i, Algebra S (A i)),
    Nonempty (∀ i, A i) ∧ Subsingleton (∀ i, A i) ∧
      ∀ {X : Type x} (p q : Term S X), satisfiesIdentityValue (ProductSpec.algebraValue M) p q

end UniversalAlgebra.IdentityPreservationSpec

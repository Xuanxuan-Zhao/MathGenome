import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.Semantics

universe s x

namespace UniversalAlgebra.EquationalCompletenessSpec

open IdentitySemanticsSpec (satisfiesIdentityValue)

def SemanticConsequenceType :=
  ∀ {S : Signature.{s}} {X : Type x},
    Set (Term S X × Term S X) → Term S X → Term S X → Prop

def semanticConsequenceValue : SemanticConsequenceType.{s, x} :=
  fun {S} {X} E p q =>
    ∀ A : NonemptyAlg.{s, max s x} S,
      (∀ ⦃a b : Term S X⦄, (a, b) ∈ E → satisfiesIdentityValue A.val.algebra a b) →
        satisfiesIdentityValue A.val.algebra p q

end UniversalAlgebra.EquationalCompletenessSpec

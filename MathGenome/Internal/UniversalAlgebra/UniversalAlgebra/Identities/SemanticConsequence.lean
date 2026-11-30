import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Semantics

universe s x

namespace UniversalAlgebra

/-- Every nonempty model of the premises `E` satisfies the identity `p ≈ q`. -/
def SemanticConsequence {S : Signature.{s}} {X : Type x}
    (E : Set (Term S X × Term S X)) (p q : Term S X) : Prop :=
  ∀ A : NonemptyAlg.{s, max s x} S,
    (∀ ⦃a b : Term S X⦄, (a, b) ∈ E → A.val.algebra.SatisfiesIdentity a b) →
      A.val.algebra.SatisfiesIdentity p q

end UniversalAlgebra

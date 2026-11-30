import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Homomorphisms
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.BooleanSignature

universe u v

namespace UniversalAlgebra.BooleanImageSpec

/-- The codomain of a surjective Boolean-signature homomorphism has a Boolean algebra
structure on its own carrier, inducing exactly the given interpretation. -/
def ExistsBooleanAlgebraOfSurjective : Prop :=
  ∀ {A : Type u} {B : Type v} [BooleanAlgebra A]
    {N : Algebra BooleanSignatureSpec.signatureValue B}
    (h : Hom (BooleanSignatureSpec.algebraValue A) N),
    Function.Surjective h.toFun →
      ∃ b : BooleanAlgebra B, @BooleanSignatureSpec.algebraValue B b = N

end UniversalAlgebra.BooleanImageSpec

import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Homomorphisms
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.TermSyntax

universe s x u v

namespace UniversalAlgebra.EvaluationNaturalitySpec

/-- A homomorphism commutes with term evaluation when the assignment is composed with it. -/
def MapEvalType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u} {B : Type v}
    {M : Algebra S A} {N : Algebra S B} (h : Hom M N) (assignment : X → A) (t : Term S X),
    h (TermSyntaxSpec.evalValue M assignment t) =
      TermSyntaxSpec.evalValue N (h ∘ assignment) t

end UniversalAlgebra.EvaluationNaturalitySpec

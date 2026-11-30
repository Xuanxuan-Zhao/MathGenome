import Mathlib.Basic.Finite.Defs
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.FullyInvariant
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Identities.Semantics
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientAlgebra

universe s x

namespace UniversalAlgebra.QuotientModelSpec

open FullyInvariantSpec (generatedValue)
open QuotientAlgebraSpec (quotientAlgebraValue quotientMapValue)

/-- The quotient of the term algebra by the fully invariant closure of the premises is nonempty. -/
def NonemptyType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} [Infinite X] (E : Set (Term S X × Term S X)),
    Nonempty (Quotient (generatedValue E).toSetoid)

/-- Every premise holds under every valuation in the quotient. -/
def SatisfiesType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} [Infinite X] (E : Set (Term S X × Term S X))
    ⦃p q : Term S X⦄, (p, q) ∈ E →
      IdentitySemanticsSpec.satisfiesIdentityValue (quotientAlgebraValue (generatedValue E)) p q

/-- The valuation sending each variable to its own class detects precisely the quotient relation. -/
def EvalEqIffType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} [Infinite X] (E : Set (Term S X × Term S X))
    (p q : Term S X),
    let θ := generatedValue E
    let v := quotientMapValue θ ∘ AbsoluteTermAlgebraSpec.variableValue
    TermSyntaxSpec.evalValue (quotientAlgebraValue θ) v p =
      TermSyntaxSpec.evalValue (quotientAlgebraValue θ) v q ↔ θ p q

end UniversalAlgebra.QuotientModelSpec

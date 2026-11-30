import Mathlib.Logic.Relation
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruence
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.TermSyntax

universe s x u

namespace UniversalAlgebra.CompatibleRelationsSpec

/-- Every term preserves a compatible relation on coordinatewise related assignments. -/
def EvalType : Prop :=
  ∀ {S : Signature.{s}} {X : Type x} {A : Type u} {M : Algebra S A} {R : A → A → Prop},
    Compatible M R → ∀ (t : Term S X) {v w : X → A},
      (∀ i, R (v i) (w i)) →
        R (TermSyntaxSpec.evalValue M v t) (TermSyntaxSpec.evalValue M w t)

/-- The left-to-right composite of two compatible relations is compatible. -/
def CompType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {R Q : A → A → Prop},
    Compatible M R → Compatible M Q → Compatible M (Relation.Comp R Q)

end UniversalAlgebra.CompatibleRelationsSpec

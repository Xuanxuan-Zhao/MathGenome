import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PinStructure
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Semantics

namespace TopicsUA.CSP.ProjectionRealizationSpec

open UniversalAlgebra

universe u v

/-- HD01. In the actual polymorphism signature of the singleton expansion,
one coordinate per symbol gives a single Boolean algebra satisfying every
identity of the polymorphism algebra. This applies to the expansion of a
core and, more generally, to the expansion of any finite nonempty template. -/
def projectionRealization : Prop :=
  ∀ {L : CSP.Signature.{u}} (D : Template.{u, v} L),
    let A := PinStructureSpec.pinExpansion D
    let S := Specs.polymorphismSignature A
    (¬ ∃ (n : Nat) (f : (Fin n → A.Carrier) → A.Carrier),
      Specs.isPolymorphism A f ∧ OperationIdentitiesSpec.taylor f) →
    ∃ pick : (s : S.Symbol) → Fin (S.arity s),
      ∀ e : ContextualIdentity S,
        (Specs.polymorphismAlgebra A).SatisfiesContextualIdentity e →
        (show Algebra S Bool from { op := fun s a => a (pick s) }).SatisfiesContextualIdentity e

end TopicsUA.CSP.ProjectionRealizationSpec

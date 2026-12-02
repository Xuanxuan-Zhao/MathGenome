import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SingletonPins
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities

namespace TopicsUA.CSP.NoTaylorHardnessSpec

open TimeModelSpec (SymbolEnumeration cspLanguage npComplete)
open PinStructureSpec (pinExpansion)

universe u v

/-- If the singleton expansion of an induced core retract has no Taylor
polymorphism, the original template's encoded CSP language is NP-complete. -/
def NPCompleteOfNoTaylor : Prop :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L) (e : SymbolEnumeration L)
    (S : Set D.Carrier) (hS : S.Nonempty),
    let C := Specs.inducedTemplate D S hS
    let P := pinExpansion C
    Specs.isCore C →
    (∃ r : Specs.hom D.toRelStructure C.toRelStructure,
      Function.LeftInverse r.val Subtype.val) →
    (¬ ∃ (n : Nat) (f : (Fin n → P.Carrier) → P.Carrier),
      Specs.isPolymorphism P f ∧ OperationIdentitiesSpec.taylor f) →
    npComplete (cspLanguage e D)

end TopicsUA.CSP.NoTaylorHardnessSpec

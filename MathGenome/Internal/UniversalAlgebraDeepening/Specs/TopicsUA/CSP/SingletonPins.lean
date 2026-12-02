import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CoreRetraction
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PinStructure
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel

namespace TopicsUA.CSP.SingletonPinsSpec

open TimeModelSpec
open PinStructureSpec (pinExpansion pinSignature)

universe u v

/-- Removing all singleton pins over a finite nonempty core gives a
polynomial-time many-one reduction of the encoded CSP languages. -/
def RemovePins : Prop :=
  ∀ {L : Signature.{u}} (C : Template.{u, v} L) (e : SymbolEnumeration L)
    (ePin : SymbolEnumeration (pinSignature C)),
    Specs.isCore C →
      manyOneReduction (cspLanguage ePin (pinExpansion C)) (cspLanguage e C)

/-- Instances in the original signature can also be viewed as pinned-signature
instances without any occurrences of pin symbols. -/
def AddPinSignature : Prop :=
  ∀ {L : Signature.{u}} (C : Template.{u, v} L) (e : SymbolEnumeration L)
    (ePin : SymbolEnumeration (pinSignature C)),
    manyOneReduction (cspLanguage e C) (cspLanguage ePin (pinExpansion C))

end TopicsUA.CSP.SingletonPinsSpec

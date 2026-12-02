import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.CoreRetraction
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.OperationIdentities
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PinStructure
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel

namespace TopicsUA.CSP.FixedTemplateDichotomySpec

open TimeModelSpec (SymbolEnumeration cspLanguage inP npComplete)

/-- The two complexity implications for a finite nonempty template, using the
singleton expansion of its minimum-image induced core retract. -/
def Dichotomy.{u, v} : Prop :=
  ∀ {L : Signature.{v}} (D : Template.{v, u} L),
    ∃ f : Specs.endomorphism D.toRelStructure,
      (∀ g : Specs.endomorphism D.toRelStructure,
        Nat.card (Set.range f.val) ≤ Nat.card (Set.range g.val)) ∧
      let C := Specs.inducedTemplate D (Set.range f.val) (Set.range_nonempty f.val)
      let P := PinStructureSpec.pinExpansion C
      let hasTaylor := ∃ (n : Nat) (t : (Fin n → P.Carrier) → P.Carrier),
        Specs.isPolymorphism P t ∧ OperationIdentitiesSpec.taylor t
      Specs.isCore C ∧
      (∃ r : Specs.hom D.toRelStructure C.toRelStructure,
        Function.LeftInverse r.val Subtype.val) ∧
      ∀ e : SymbolEnumeration L,
        (hasTaylor → inP (cspLanguage e D)) ∧
        (¬ hasTaylor → npComplete (cspLanguage e D))

end TopicsUA.CSP.FixedTemplateDichotomySpec

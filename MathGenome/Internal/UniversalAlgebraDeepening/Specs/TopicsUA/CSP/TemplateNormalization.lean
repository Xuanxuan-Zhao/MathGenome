import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.SingletonPins

namespace TopicsUA.CSP.TemplateNormalizationSpec

open PinStructureSpec (pinSignature pinExpansion)
open TimeModelSpec (SymbolEnumeration cspLanguage manyOneReduction)
open TopicsUA.Tame.TaylorIdentitySpec (idempotentOperation)

universe u v

/-- A fixed finite template retracts onto an induced core. The core has the same
satisfiable instances, and its singleton expansion has precisely its idempotent
polymorphisms. The singleton expansion is polynomial-time equivalent to both the
core and the original template in the explicit word encoding. -/
def ExistsCorePinNormalization : Prop :=
  ∀ {L : Signature.{u}} (D : Template.{u, v} L),
    ∃ f : Specs.endomorphism D.toRelStructure,
      (∀ g : Specs.endomorphism D.toRelStructure,
        Nat.card (Set.range f.val) ≤ Nat.card (Set.range g.val)) ∧
      let C := Specs.inducedTemplate D (Set.range f.val) (Set.range_nonempty f.val)
      let P := pinExpansion C
      Specs.isCore C ∧
      Specs.isHom C.toRelStructure D.toRelStructure Subtype.val ∧
      ∃ r : Specs.hom D.toRelStructure C.toRelStructure,
        Function.LeftInverse r.val Subtype.val ∧
        (∀ I : Instance L, Specs.satisfiable I C ↔ Specs.satisfiable I D) ∧
        (∀ {n : Nat} (op : (Fin n → C.Carrier) → C.Carrier),
          Specs.isPolymorphism P op ↔ Specs.isPolymorphism C op ∧ idempotentOperation op) ∧
        ∀ (e : SymbolEnumeration L) (ePin : SymbolEnumeration (pinSignature C)),
          manyOneReduction (cspLanguage e C) (cspLanguage ePin P) ∧
          manyOneReduction (cspLanguage ePin P) (cspLanguage e C) ∧
          manyOneReduction (cspLanguage e D) (cspLanguage ePin P) ∧
          manyOneReduction (cspLanguage ePin P) (cspLanguage e D)

end TopicsUA.CSP.TemplateNormalizationSpec

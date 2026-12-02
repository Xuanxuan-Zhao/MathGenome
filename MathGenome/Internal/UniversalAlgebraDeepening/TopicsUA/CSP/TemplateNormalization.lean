import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TemplateNormalization
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.CoreRetraction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PinStructure
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.SingletonPins
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeComposition

namespace TopicsUA.CSP.Template

open TimeModelSpec (SymbolEnumeration Word cspLanguage manyOneReduction)

universe u v

/-- Changing only the template in the common signature preserves the encoded
language whenever instance satisfiability agrees pointwise. -/
private theorem cspLanguage_iff_of_satisfiable_iff {L : Signature.{u}}
    {C D : Template.{u, v} L}
    (h : ∀ I : Instance L, I.Satisfiable C ↔ I.Satisfiable D)
    (e : SymbolEnumeration L) (w : Word) :
    cspLanguage e C w ↔ cspLanguage e D w := by
  exact exists_congr fun I => and_congr_right fun _ => h I

/-- The core retract and its singleton expansion normalize the original CSP,
with a polynomial-time many-one reduction in each direction. -/
theorem exists_core_pin_normalization :
    TemplateNormalizationSpec.ExistsCorePinNormalization.{u, v} := by
  intro L D
  obtain ⟨f, hmin, hcore, hinc, r, hretract, hsat⟩ := D.exists_core_retract
  let C := D.induced (Set.range f.val) (Set.range_nonempty f.val)
  refine ⟨f, hmin, hcore, hinc, r, hretract, hsat, ?_, ?_⟩
  · intro n op
    exact C.pinExpansion_isPolymorphism_iff op
  · intro e ePin
    have hlang := cspLanguage_iff_of_satisfiable_iff hsat e
    have toCore : manyOneReduction (cspLanguage e D) (cspLanguage e C) :=
      ⟨id, polyTime_id id, fun w => (hlang w).symm⟩
    have fromCore : manyOneReduction (cspLanguage e C) (cspLanguage e D) :=
      ⟨id, polyTime_id id, hlang⟩
    have addPins := SingletonPins.addPinSignature C e ePin
    have removePins := SingletonPins.removePins C e ePin hcore
    exact ⟨addPins, removePins, ManyOneReduction.trans toCore addPins,
      ManyOneReduction.trans removePins fromCore⟩

end TopicsUA.CSP.Template

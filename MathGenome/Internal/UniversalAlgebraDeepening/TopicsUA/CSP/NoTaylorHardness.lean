import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.NoTaylorHardness
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.BooleanHardTemplate
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BooleanInterpretation
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Certificates
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PrimitivePositiveReduction
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TemplateNormalization

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.BooleanHardTemplate
namespace TopicsUA.CSP.Template

open TimeModelSpec (SymbolEnumeration cspLanguage manyOneReduction)
private theorem booleanRelations_nonempty (s : BooleanHardTemplate.signature.Symbol) :
    (BooleanHardTemplate.template.Rel s).Nonempty := by
  cases s with
  | E =>
    refine ⟨![false, true], ?_⟩
    change false ≠ true
    decide
  | Q =>
    refine ⟨![true, false, false], ?_⟩
    change 1 + 0 + 0 = (1 : Nat)
    rfl

/-- The hardness reduction uses the NP-hardness of the fixed Boolean template
and removes the pins from the resulting instances over the induced core. -/
theorem npComplete_of_noTaylor_conditional.{u, v}
    (_cnfReduction : BooleanHardTemplateSpec.CNFReduction)
    (_cnfCorrect : BooleanHardTemplateSpec.CNFToCspCorrect)
    (_cnfTime : BooleanHardTemplateSpec.CNFToCspTime)
    (_gadgetCorrect : BooleanHardTemplateSpec.GadgetCorrect)
    (_gadgetSize : BooleanHardTemplateSpec.GadgetSize)
    (booleanComplete : BooleanHardTemplateSpec.NPComplete) :
    NoTaylorHardnessSpec.NPCompleteOfNoTaylor.{u, v} := by
  intro L D e S hS C P hcore hretract hnoTaylor
  let ePin : SymbolEnumeration (pinSignature C) := Fintype.equivFin _
  obtain ⟨interpretation⟩ :=
    C.booleanInterpretation BooleanHardTemplate.template.Rel hnoTaylor booleanRelations_nonempty
  have gadgetReduction := PrimitivePositiveReduction.interpretationReduction P
    BooleanHardTemplate.template ePin BooleanHardTemplate.enumeration interpretation
  obtain ⟨_, _, _, f, hfTime, _, _, hfCorrect⟩ := gadgetReduction
  have toPins : manyOneReduction BooleanHardTemplate.language (cspLanguage ePin P) :=
    ⟨f, hfTime, hfCorrect⟩
  have removePins : manyOneReduction (cspLanguage ePin P) (cspLanguage e C) :=
    SingletonPins.removePins C e ePin hcore

  -- The core and the original template use the same encoded instances.
  obtain ⟨r, _⟩ := hretract
  have hsat (I : Instance L) : I.Satisfiable C ↔ I.Satisfiable D :=
    ⟨fun ⟨a, ha⟩ => ⟨_, ha.comp_hom (D.induced_inclusion hS)⟩,
      fun ⟨a, ha⟩ => ⟨_, ha.comp_hom r.property⟩⟩
  have fromCore : manyOneReduction (cspLanguage e C) (cspLanguage e D) :=
    ⟨id, polyTime_id id, fun _ => exists_congr fun I => and_congr_right fun _ => hsat I⟩

  exact ⟨cspLanguage_inNP e D,
    ManyOneReduction.npHard
      (ManyOneReduction.trans toPins (ManyOneReduction.trans removePins fromCore))
      booleanComplete.2⟩

end TopicsUA.CSP.Template

universe v8_closure_8be1d0c436eb1186_u0 v8_closure_8be1d0c436eb1186_u1
theorem _root_.«TopicsUA».«CSP».«Template».«npComplete_of_noTaylor» : _root_.«TopicsUA».«CSP».«NoTaylorHardnessSpec».«NPCompleteOfNoTaylor».{v8_closure_8be1d0c436eb1186_u0, v8_closure_8be1d0c436eb1186_u1} :=
  @_root_.«TopicsUA».«CSP».«Template».«npComplete_of_noTaylor_conditional».{v8_closure_8be1d0c436eb1186_u0, v8_closure_8be1d0c436eb1186_u1} (@_root_.«TopicsUA».«CSP».«BooleanHardTemplate».«cnfLanguage_reduces») (@_root_.«TopicsUA».«CSP».«BooleanHardTemplate».«cnfToCsp_correct») (@_root_.«TopicsUA».«CSP».«BooleanHardTemplate».«cnfToCsp_polyTime») (@_root_.«TopicsUA».«CSP».«BooleanHardTemplate».«gadget_correct») (@_root_.«TopicsUA».«CSP».«BooleanHardTemplate».«gadget_size») (@_root_.«TopicsUA».«CSP».«BooleanHardTemplate».«npComplete»)

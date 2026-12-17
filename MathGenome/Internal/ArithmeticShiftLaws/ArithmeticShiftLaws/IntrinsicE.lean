import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.IntrinsicE
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ModelSampling
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.KernelFields
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueRepresentation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueErgodic

import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MixingCriterion
open MeasureTheory ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec

namespace ArithmeticShiftLaws.IntrinsicE

theorem intrinsicInformation_conditional.{u, v} :
    IntrinsicESpec.intrinsicInformationStatement.{u, v} := by
  intro E I _ _ _ μ κ joint hmodel Q P X K
  let B : BackgroundSpec.Point I × Path E → Path (BackgroundSpec.Site I) :=
    BackgroundSpec.expandBackground ∘ Prod.fst
  have hB : Measurable B := measurableExpandBackground.comp measurable_fst
  have hX : Measurable X := measurable_snd
  have hrec := ModelSampling.recovery μ κ joint hmodel
  obtain ⟨hstat, hzero, hprod⟩ :=
    (RecoveryBridge.realizationRecovery joint B X hB hX K).mpr
      ⟨fun b j => κ (b j),
        Measurable.of_eval fun j => hmodel.2.1.comp (measurable_pi_apply j),
        Filter.EventuallyEq.rfl, hrec⟩
  obtain ⟨k, hK, hobs, hp, hf, ht, hsite, _, _, hent⟩ :=
    KernelFields.realizedRecovery joint B X hB hX hstat hzero K hprod
  have hunique (l : Path E → Path (ProbabilityMeasure E))
      (hl : ∀ j : ℤ, IsConditionalLaw Q (observedField Q id {i | i < j})
        (fun x => x j) (fun x => l x j)) : k =ᵐ[Q] l :=
    KernelFields.observedUniqueness (ModelSpec.observationLaw joint) k l
      hobs.2.2.2.2.2.1 hl
  exact ⟨k, hK, hobs, hunique, hp, hf, ht, hsite, hent⟩

theorem ergodicLaws_conditional.{u, v} : IntrinsicESpec.ergodicLawsStatement.{u, v} := by
  intro E _ _ law
  exact ⟨fun h => residueRepresentation law h.1 h.2,
    fun h => (residueSamplingErgodic.{u, v} law h).symm⟩

theorem ergodicEquivalences_conditional.{u, v}
    (hCriterion : MixingCriterionSpec.mixingCriterionStatement.{u, v}) :
    IntrinsicESpec.ergodicEquivalencesStatement.{u, v} := by
  intro E _ _ law hmodel hergodic
  obtain ⟨htotal, hweak⟩ := hCriterion law hmodel hergodic
  exact ⟨htotal.trans hweak.symm, hweak⟩

end ArithmeticShiftLaws.IntrinsicE

universe v8_closure_ce1163e94f9830b1_u0 v8_closure_ce1163e94f9830b1_u1
theorem _root_.«ArithmeticShiftLaws».«IntrinsicE».«ergodicEquivalences» : _root_.«ArithmeticShiftLaws».«IntrinsicESpec».«ergodicEquivalencesStatement».{v8_closure_ce1163e94f9830b1_u0, v8_closure_ce1163e94f9830b1_u1} :=
  @_root_.«ArithmeticShiftLaws».«IntrinsicE».«ergodicEquivalences_conditional».{v8_closure_ce1163e94f9830b1_u0, v8_closure_ce1163e94f9830b1_u1} (@_root_.«ArithmeticShiftLaws».«MixingCriterion».«mixingCriterion».{v8_closure_ce1163e94f9830b1_u0, v8_closure_ce1163e94f9830b1_u1})
theorem _root_.«ArithmeticShiftLaws».«IntrinsicE».«ergodicLaws» : _root_.«ArithmeticShiftLaws».«IntrinsicESpec».«ergodicLawsStatement».{v8_closure_ce1163e94f9830b1_u0, v8_closure_ce1163e94f9830b1_u1} :=
  @_root_.«ArithmeticShiftLaws».«IntrinsicE».«ergodicLaws_conditional».{v8_closure_ce1163e94f9830b1_u0, v8_closure_ce1163e94f9830b1_u1}
theorem _root_.«ArithmeticShiftLaws».«IntrinsicE».«intrinsicInformation» : _root_.«ArithmeticShiftLaws».«IntrinsicESpec».«intrinsicInformationStatement».{v8_closure_ce1163e94f9830b1_u0, v8_closure_ce1163e94f9830b1_u1} :=
  @_root_.«ArithmeticShiftLaws».«IntrinsicE».«intrinsicInformation_conditional».{v8_closure_ce1163e94f9830b1_u0, v8_closure_ce1163e94f9830b1_u1}

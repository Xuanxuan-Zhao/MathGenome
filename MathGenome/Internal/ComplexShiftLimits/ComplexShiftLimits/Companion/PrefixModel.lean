import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrefixModel
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingModel

open MeasureTheory
open OrdinaryV89

namespace ComplexShiftLimits.Companion.PrefixModel

open PrefixModelSpec

noncomputable section

abbrev BorelPresentation : borelPresentationType := CodingModelSpec.BorelPresentation
abbrev Cutoff : cutoffType := CodingModelSpec.Cutoff
abbrev scaleCutoff : scaleCutoffType := CodingModelSpec.scaleCutoff
abbrev uniformPrefix : uniformPrefixType := CodingModelSpec.uniformPrefix

/-- The Borel data and consistent prefix laws, before either dilation hypothesis. -/
abbrev PrefixData : prefixDataType := CodingModelSpec.PrefixData

set_option linter.dupNamespace false in
/-- The model with the dilation law and a measurable inverse on each divisible class. -/
abbrev PrefixModel : prefixModelType := CodingModelSpec.PrefixModel

abbrev DilationInverse : dilationInverseType := @CodingModelSpec.PrefixData.DilationInverse
abbrev cutoffEvent : cutoffEventType := @CodingModelSpec.PrefixData.cutoffEvent
abbrev phase : phaseType := @CodingModelSpec.PrefixData.phase

abbrev reference : referenceType := @CodingModelSpec.PrefixData.reference
abbrev completedSpace : completedSpaceType := @CodingModelSpec.PrefixData.completedSpace
abbrev invariant : invariantType := @CodingModelSpec.PrefixData.invariant
abbrev lowPrimeInformation : lowPrimeInformationType := @CodingModelSpec.PrefixData.lowPrimeInformation
abbrev Readable : readableType := @CodingModelSpec.PrefixData.Readable
abbrev expectation : expectationType := @CodingModelSpec.PrefixData.expectation
abbrev raw : rawType := @CodingRawSpec.raw

abbrev Observable : observableType := @CodingObservableSpec.Observable
abbrev shift : shiftType := @CodingObservableSpec.shift
abbrev letter : letterType := @CodingObservableSpec.letter
abbrev word : wordType := @CodingObservableSpec.word

theorem referenceProbability : PrefixModelSpec.referenceProbability :=
  CodingModel.reference_probability

theorem informationLeCompleted : PrefixModelSpec.informationLeCompleted :=
  CodingModel.information_le_completed

theorem zeroObservable : PrefixModelSpec.zeroObservable := by
  intro Ω _ P χ hχ
  let O : Observable P :=
    { V := fun _ => 0
      measurable_V := measurable_const.nullMeasurable
      finite_range := (Set.finite_singleton 0).subset (by
        rintro _ ⟨x, rfl⟩
        exact Set.mem_singleton 0)
      abs_le_one := fun _ => by simp
      χ := χ
      sign := hχ
      dilate := fun _ => Filter.Eventually.of_forall (fun _ => by simp) }
  exact ⟨O, rfl, fun _ => rfl⟩

end

end ComplexShiftLimits.Companion.PrefixModel

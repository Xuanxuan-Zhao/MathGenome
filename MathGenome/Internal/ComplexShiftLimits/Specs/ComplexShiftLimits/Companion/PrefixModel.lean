import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingRaw
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingObservable

open MeasureTheory
open OrdinaryV89

namespace ComplexShiftLimits.Companion.PrefixModelSpec

noncomputable section

universe u

def borelPresentationType := (Ω : Type u) → [MeasurableSpace Ω] → Type (u + 1)
def borelPresentationValue : borelPresentationType := CodingModelSpec.BorelPresentation

def cutoffType := Type
def cutoffValue : cutoffType := CodingModelSpec.Cutoff
def scaleCutoffType := ℕ+ → CodingModelSpec.Cutoff → CodingModelSpec.Cutoff
def scaleCutoffValue : scaleCutoffType := CodingModelSpec.scaleCutoff
def uniformPrefixType := CodingModelSpec.Cutoff → Measure ℝ
def uniformPrefixValue : uniformPrefixType := CodingModelSpec.uniformPrefix

-- Both interfaces use the same underlying Borel and measure data.
abbrev prefixDataType := CodingModelSpec.prefixDataType.{u}
abbrev prefixModelType := CodingModelSpec.prefixModelType.{u}
def prefixDataValue : prefixDataType.{u} := CodingModelSpec.PrefixData
def prefixModelValue : prefixModelType.{u} := CodingModelSpec.PrefixModel

open CodingModelSpec (PrefixData PrefixModel Cutoff)

def dilationInverseType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixData Ω → ℕ+ → Type u
def dilationInverseValue : dilationInverseType.{u} := @PrefixData.DilationInverse

def cutoffEventType := ∀ {Ω : Type u} [MeasurableSpace Ω], PrefixData Ω → Cutoff → Set Ω
def cutoffEventValue : cutoffEventType.{u} := @PrefixData.cutoffEvent
abbrev phaseType := CodingModelSpec.phaseType.{u}
def phaseValue : phaseType.{u} := @PrefixData.phase

abbrev referenceType := CodingModelSpec.referenceType.{u}
abbrev completedSpaceType := CodingModelSpec.completedSpaceType.{u}
abbrev invariantType := CodingModelSpec.invariantType.{u}
abbrev lowPrimeInformationType := CodingModelSpec.lowPrimeInformationType.{u}
set_option linter.checkUnivs false in
abbrev readableType := CodingModelSpec.readableType
set_option linter.checkUnivs false in
abbrev expectationType := CodingModelSpec.expectationType
abbrev rawType := CodingRawSpec.rawType.{u}

def referenceValue : referenceType.{u} := @PrefixData.reference
def completedSpaceValue : completedSpaceType.{u} := @PrefixData.completedSpace
def invariantValue : invariantType.{u} := @PrefixData.invariant
def lowPrimeInformationValue : lowPrimeInformationType.{u} := @PrefixData.lowPrimeInformation
def readableValue : readableType := @PrefixData.Readable
def expectationValue : expectationType := @PrefixData.expectation
def rawValue : rawType.{u} := @CodingRawSpec.raw

abbrev observableType := CodingObservableSpec.observableType.{u}
abbrev shiftType := CodingObservableSpec.shiftType.{u}
abbrev letterType := CodingObservableSpec.letterType.{u}
abbrev wordType := CodingObservableSpec.wordType.{u}

def observableValue : observableType.{u} := @CodingObservableSpec.Observable
def shiftValue : shiftType.{u} := @CodingObservableSpec.shift
def letterValue : letterType.{u} := @CodingObservableSpec.letter
def wordValue : wordType.{u} := @CodingObservableSpec.word

def referenceProbability : Prop := CodingModelSpec.referenceProbabilityStatement.{u}
def informationLeCompleted : Prop := CodingModelSpec.informationLeCompletedStatement.{u}

def zeroObservable : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixModel Ω) (χ : ℕ+ → ℝ),
    (∀ a, χ a = -1 ∨ χ a = 1) →
      ∃ O : CodingObservableSpec.Observable P, O.χ = χ ∧ ∀ x, O.V x = 0

end

end ComplexShiftLimits.Companion.PrefixModelSpec

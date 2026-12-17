import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Residues
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrefixModel
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ArithmeticShiftLaws.BPrefixModelSpecs

noncomputable section

universe u v w

open OrdinaryV89.CodingModelSpec (PrefixData Cutoff uniformPrefix)
open ComplexShiftLimits.Companion

-- The prefix objects use the canonical MathGenome data and the same measurable spaces.
abbrev borelPresentationType := PrefixModelSpec.borelPresentationType
def borelPresentationValue : borelPresentationType := PrefixModelSpec.borelPresentationValue

abbrev cutoffType := PrefixModelSpec.cutoffType
def cutoffValue : cutoffType := PrefixModelSpec.cutoffValue

abbrev scaleCutoffType := PrefixModelSpec.scaleCutoffType
def scaleCutoffValue : scaleCutoffType := PrefixModelSpec.scaleCutoffValue

abbrev uniformPrefixType := PrefixModelSpec.uniformPrefixType
def uniformPrefixValue : uniformPrefixType := PrefixModelSpec.uniformPrefixValue

abbrev prefixDataType := PrefixModelSpec.prefixDataType
def prefixDataValue : prefixDataType := PrefixModelSpec.prefixDataValue

abbrev prefixModelType := PrefixModelSpec.prefixModelType
def prefixModelValue : prefixModelType := PrefixModelSpec.prefixModelValue

abbrev dilationInverseType := PrefixModelSpec.dilationInverseType
def dilationInverseValue : dilationInverseType := PrefixModelSpec.dilationInverseValue

abbrev cutoffEventType := PrefixModelSpec.cutoffEventType
def cutoffEventValue : cutoffEventType := PrefixModelSpec.cutoffEventValue

abbrev phaseType := PrefixModelSpec.phaseType
def phaseValue : phaseType := PrefixModelSpec.phaseValue

abbrev referenceType := PrefixModelSpec.referenceType
def referenceValue : referenceType := PrefixModelSpec.referenceValue

abbrev completedSpaceType := PrefixModelSpec.completedSpaceType
def completedSpaceValue : completedSpaceType := PrefixModelSpec.completedSpaceValue

abbrev invariantType := PrefixModelSpec.invariantType
def invariantValue : invariantType := PrefixModelSpec.invariantValue

abbrev lowPrimeInformationType := PrefixModelSpec.lowPrimeInformationType
def lowPrimeInformationValue : lowPrimeInformationType := PrefixModelSpec.lowPrimeInformationValue

set_option linter.checkUnivs false in
abbrev readableType := PrefixModelSpec.readableType
def readableValue : readableType := PrefixModelSpec.readableValue

set_option linter.checkUnivs false in
abbrev expectationType := PrefixModelSpec.expectationType
def expectationValue : expectationType := PrefixModelSpec.expectationValue

abbrev observableType := PrefixModelSpec.observableType
def observableValue : observableType := PrefixModelSpec.observableValue

abbrev shiftType := PrefixModelSpec.shiftType
def shiftValue : shiftType := PrefixModelSpec.shiftValue

abbrev letterType := PrefixModelSpec.letterType
def letterValue : letterType := PrefixModelSpec.letterValue

abbrev wordType := PrefixModelSpec.wordType
def wordValue : wordType := PrefixModelSpec.wordValue

def normalizedPrefixStatement : Prop :=
  ∀ t : Cutoff, uniformPrefix t = (ENNReal.ofReal t.val)⁻¹ • volume.restrict (Ioc 0 t.val)

def jointLawStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixData Ω) (t : Cutoff),
    Measure.map (fun x => (P.u x, P.z x)) (P.M t) =
      (uniformPrefix t).prod ResidueSpecs.haarValue

def primeIndependenceStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixData Ω) (t : Cutoff),
    iIndepFun (fun (p : Nat.Primes) x => P.z x p) (P.M t)

def phaseDivisibilityStatement : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (P : PrefixData Ω) (a : ℕ+),
    letI : NeZero a.val := ⟨a.property.ne'⟩
    P.phase a = {x | ResidueSpecs.dividesValue a.val (P.z x)}

def standardBorelStatement : Prop := OrdinaryV89.CodingModelSpec.standardBorelStatement.{u}
def phaseMeasurableStatement : Prop := OrdinaryV89.CodingModelSpec.phaseMeasurableStatement.{u}
def referenceProbabilityStatement : Prop := OrdinaryV89.CodingModelSpec.referenceProbabilityStatement.{u}
def prefixAbsolutelyContinuousStatement : Prop :=
  OrdinaryV89.CodingModelSpec.prefixAbsolutelyContinuousStatement.{u}
def informationLeCompletedStatement : Prop :=
  OrdinaryV89.CodingModelSpec.informationLeCompletedStatement.{u}
def shiftPreservesStatement : Prop := OrdinaryV89.CodingObservableSpec.shiftPreservesStatement.{u}
def letterPropertiesStatement : Prop := OrdinaryV89.CodingObservableSpec.letterPropertiesStatement.{u}
def wordPropertiesStatement : Prop := OrdinaryV89.CodingObservableSpec.wordPropertiesStatement.{u}
def dilationIdentitiesStatement : Prop :=
  OrdinaryV89.CodingObservableSpec.dilationIdentitiesStatement.{u}
def borelObservableVersionStatement : Prop :=
  OrdinaryV89.CodingObservableSpec.borelObservableVersionStatement.{u}
def simultaneousVersionsStatement : Prop :=
  OrdinaryV89.CodingObservableSpec.simultaneousVersionsStatement.{u, v, w}

end

end ArithmeticShiftLaws.BPrefixModelSpecs

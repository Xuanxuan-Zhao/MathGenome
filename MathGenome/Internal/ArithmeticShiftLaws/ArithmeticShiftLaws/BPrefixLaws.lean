import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BPrefixLaws
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PrefixLaws

open ComplexShiftLimits.Companion

namespace ArithmeticShiftLaws.BPrefixLaws

noncomputable section

universe v w k

abbrev raw : BPrefixLawsSpecs.rawType.{v} := OrdinaryV89.CodingRawSpec.raw

theorem restrictRaw : BPrefixLawsSpecs.restrictRawStatement.{v} :=
  PrefixLaws.restrictRaw

theorem uniqueRaw : BPrefixLawsSpecs.uniqueRawStatement.{v} :=
  PrefixLaws.uniqueRaw

theorem nullEquivalence : BPrefixLawsSpecs.nullEquivalenceStatement.{v} :=
  PrefixLaws.nullEquivalence

theorem dilationLaw : BPrefixLawsSpecs.dilationLawStatement.{v} :=
  PrefixLaws.dilationLaw

theorem dilationRaw : BPrefixLawsSpecs.dilationRawStatement.{v} := by
  intro Ω _ P a
  exact (dilationLaw P.toPrefixData a).mpr (P.dilation_law a)

theorem changeOfVariables : BPrefixLawsSpecs.changeOfVariablesStatement.{v, w} :=
  PrefixLaws.changeOfVariables

theorem invariantTime : BPrefixLawsSpecs.invariantTimeStatement.{v} :=
  PrefixLaws.invariantTime

theorem commonVersions : BPrefixLawsSpecs.commonVersionsStatement.{v, w, k} :=
  PrefixLaws.commonVersions

theorem invariantHaar : BPrefixLawsSpecs.invariantHaarStatement.{v} :=
  PrefixLaws.invariantHaar

theorem remainingCoordinates : BPrefixLawsSpecs.remainingCoordinatesStatement.{v} :=
  PrefixLaws.remainingCoordinates

theorem shiftStability : BPrefixLawsSpecs.shiftStabilityStatement.{v} :=
  PrefixLaws.shiftStability

theorem dilationTrace : BPrefixLawsSpecs.dilationTraceStatement.{v} :=
  PrefixLaws.dilationTrace

end

end ArithmeticShiftLaws.BPrefixLaws

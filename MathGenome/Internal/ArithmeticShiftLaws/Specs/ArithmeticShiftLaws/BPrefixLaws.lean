import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BPrefixModel
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrefixLaws

open MeasureTheory
open ComplexShiftLimits.Companion

namespace ArithmeticShiftLaws.BPrefixLawsSpecs

noncomputable section

universe v w k

abbrev rawType := PrefixModelSpec.rawType.{v}

/-- The raw measure is assembled from the scaled prefix laws on disjoint slabs. -/
def rawValue : rawType.{v} := PrefixModelSpec.rawValue

/-- Restriction to a positive real cutoff recovers the scaled prefix law. -/
def restrictRawStatement : Prop := PrefixLawsSpec.restrictRaw.{v}

/-- The raw law is sigma-finite and uniquely determined by its prefix restrictions. -/
def uniqueRawStatement : Prop := PrefixLawsSpec.uniqueRaw.{v}

/-- The common reference measure and the raw measure have the same null sets. -/
def nullEquivalenceStatement : Prop := PrefixLawsSpec.nullEquivalence.{v}

/-- The prefix dilation laws are equivalent to the unscaled raw pushforward identity. -/
def dilationLawStatement : Prop := PrefixLawsSpec.dilationLaw.{v}

/-- In a full prefix model, dilation transports raw measure onto the zero phase. -/
def dilationRawStatement : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : BPrefixModelSpecs.prefixModelValue Ω) (a : ℕ+),
    Measure.map (P.D a) (rawValue P.toPrefixData) =
      (rawValue P.toPrefixData).restrict (P.toPrefixData.phase a)

/-- Substitution on measurable restrictions uses the raw laws with no normalization. -/
def changeOfVariablesStatement : Prop := PrefixLawsSpec.changeOfVariables.{v, w}

def invariantTimeStatement : Prop := PrefixLawsSpec.invariantTime.{v}

/-- One family of conditional expectations works for every positive real cutoff. -/
def commonVersionsStatement : Prop := PrefixLawsSpec.commonVersions.{v, w, k}

/-- Conditional on the invariant field, the full residue system has Haar law. -/
def invariantHaarStatement : Prop := PrefixLawsSpec.invariantHaar.{v}

/-- Given the invariant field and all low-prime coordinates, the remaining
coordinates jointly have product Haar law. -/
def remainingCoordinatesStatement : Prop := PrefixLawsSpec.remainingCoordinates.{v}

/-- Both information fields are preserved by every signed power of the shift. -/
def shiftStabilityStatement : Prop := PrefixLawsSpec.shiftStability.{v}

/-- A dilation supported on low primes identifies the retained information with
its trace on the zero phase modulo null sets. -/
def dilationTraceStatement : Prop := PrefixLawsSpec.dilationTrace.{v}

end

end ArithmeticShiftLaws.BPrefixLawsSpecs

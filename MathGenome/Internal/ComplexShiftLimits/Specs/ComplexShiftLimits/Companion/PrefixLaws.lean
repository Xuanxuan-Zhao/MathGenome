import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrefixModel
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Prefix

open MeasureTheory

namespace ComplexShiftLimits.Companion.PrefixLawsSpec

open OrdinaryV89.CodingModelSpec OrdinaryV89.CodingRawSpec
open OrdinaryV89.CodingInvariantSpec OrdinaryV89.CodingTransportSpec
open OrdinaryV89.CodingObservableSpec OrdinaryV89.CodingScaleSpec

universe v w k

def prefixDensity : Prop := prefixDensityStatement.{v}
def restrictRaw : Prop := restrictRawStatement.{v}
def uniqueRaw : Prop := uniqueRawStatement.{v}
def rawMarginal : Prop := rawMarginalStatement.{v}
def nullEquivalence : Prop := nullEquivalenceStatement.{v}
def shiftRaw : Prop := shiftRawStatement.{v}

/-- The equivalence is valid before imposing the inverse hypothesis. -/
def dilationLaw : Prop := dilationLawStatement.{v}
def dilationNonsingular : Prop := OrdinaryV89.CodingRawSpec.dilationNonsingularStatement.{v}
def inverseNonsingular : Prop := inverseNonsingularStatement.{v}
def changeOfVariables : Prop := changeOfVariablesStatement.{v, w}

def invariantTime : Prop := invariantTimeStatement.{v}
def invariantHaar : Prop := invariantHaarStatement.{v}
def remainingCoordinates : Prop := remainingCoordinatesStatement.{v}
def coprimeCoordinates : Prop := coprimeCoordinatesStatement.{v}
def coprimePhases : Prop := coprimePhasesStatement.{v}

/-- Each test is integrable on every prefix, and one family represents the
conditional expectations for every positive real cutoff. -/
def commonVersions : Prop := ShiftLimits.Coding.PrefixSpec.commonVersionsStatement.{v, w, k}
def readableVersions : Prop := simultaneousVersionsStatement.{v, w, k}
def signedObservableVersions : Prop :=
  dilationIdentitiesStatement.{v} ∧ borelObservableVersionStatement.{v}

def shiftStability : Prop := shiftInformationStatement.{v}
def phaseInvariant : Prop := phaseInvariantStatement.{v}
def dilationTrace : Prop := ShiftLimits.Coding.PrefixSpec.dilationTraceStatement.{v}
def rescaling : Prop := rescaleStatement.{v}

/-- Countably many reference-almost-sure identities hold together on a Borel
set preserved by all shifts and dilations and by each inverse on its phase. -/
def simultaneousConull : Prop :=
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixModel Ω)
    {ι : Type w} [Countable ι] (A : ι → Set Ω),
    (∀ j, ∀ᵐ x ∂P.toPrefixData.reference, x ∈ A j) →
    ∃ B : Set Ω, MeasurableSet B ∧
      (∀ᵐ x ∂P.toPrefixData.reference, x ∈ B) ∧
      (∀ t, ∀ᵐ x ∂P.M t, x ∈ B) ∧
      (∀ j, B ⊆ A j) ∧
      (∀ i : ℤ, Set.MapsTo (shift P i) B B) ∧
      (∀ a : ℕ+, Set.MapsTo (P.D a) B B) ∧
      (∀ a : ℕ+, Set.MapsTo (inverse P.toPrefixData a (P.dilationInverse a))
        (B ∩ P.toPrefixData.phase a) B)

end ComplexShiftLimits.Companion.PrefixLawsSpec

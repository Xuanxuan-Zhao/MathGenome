import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingTransport
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingScale

open MeasureTheory
open scoped ENNReal

namespace ShiftLimits.Coding.PrefixSpec

open OrdinaryV89.CodingModelSpec OrdinaryV89.CodingRawSpec OrdinaryV89.CodingInvariantSpec
open OrdinaryV89.CodingTransportSpec OrdinaryV89.CodingObservableSpec
open OrdinaryV89.CodingScaleSpec

universe v w k

/-- Restricting raw measure recovers every scaled prefix. The raw dilation law
is equivalent to the prefix dilation laws, with substitution on restrictions. -/
def rawLawsStatement : Prop :=
  restrictRawStatement.{v} ∧ uniqueRawStatement.{v} ∧ dilationLawStatement.{v} ∧
    changeOfVariablesStatement.{v, w}

/-- The time coordinate is invariant, and the remaining prime coordinates
have their joint product Haar law after conditioning on retained information. -/
def conditionalLawsStatement : Prop :=
  invariantTimeStatement.{v} ∧ invariantHaarStatement.{v} ∧ remainingCoordinatesStatement.{v}

/-- Both the invariant field and the retained field are stable under all signed shifts. -/
def shiftStabilityStatement : Prop := shiftInformationStatement.{v}

/-- Smooth dilation identifies retained information with its completed trace on the phase. -/
def dilationTraceStatement : Prop :=
  ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] (P : PrefixModel Ω) (a : ℕ+) (R : ℝ),
    (∀ p : Nat.Primes, p.val ∣ a.val → (p.val : ℝ) ≤ R) →
    let Q := P.toPrefixData
    let L := Q.lowPrimeInformation R
    let ν := @Measure.restrict Ω mΩ (@PrefixData.reference Ω mΩ Q) (@PrefixData.phase Ω mΩ Q a)
    let inv := @inverse Ω mΩ Q a (@PrefixModel.dilationInverse Ω mΩ P a)
    MeasurableSet[L] (@PrefixData.phase Ω mΩ Q a) ∧
    @aeClosure Ω mΩ (@PrefixData.reference Ω mΩ Q) (L.comap (@PrefixData.D Ω mΩ Q a)) = L ∧
    @aeClosure Ω mΩ ν (L.comap inv) = @aeClosure Ω mΩ ν L

/-- The rescaled prefix law, time coordinate and raw measure, with the same
completed information and observables. -/
def rescalingStatement : Prop := rescaleStatement.{v}

/-- Simultaneous representatives for a countable family of readable arrays. -/
def readableVersionsStatement : Prop := simultaneousVersionsStatement.{v, w, k}

/-- Every test is integrable on each completed prefix. One measurable family
then represents the conditional expectations simultaneously under every prefix.
The Banach target includes both real and complex tests. -/
def commonVersionsStatement : Prop :=
  ∀ {E : Type k} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E],
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (R : ℝ),
    ∃ h : ∀ t, P.M t ≪ P.reference,
    ∀ {ι : Type w} [Countable ι] (f : ι → Ω → E),
      (∀ i t, Integrable (f i) (completedPrefix P t (h t))) →
      ∃ g : ι → Ω → E, (∀ i, Measurable[P.lowPrimeInformation R] (g i)) ∧
        ∀ t : Cutoff, ∀ᵐ x ∂P.M t, ∀ i,
          g i x = (completedPrefix P t (h t))[f i | P.lowPrimeInformation R] x

/-- The same conclusion for one test. -/
def commonVersionStatement : Prop :=
  ∀ {E : Type k} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E],
  ∀ {Ω : Type v} [MeasurableSpace Ω] (P : PrefixData Ω) (R : ℝ),
    ∃ h : ∀ t, P.M t ≪ P.reference,
    ∀ f : Ω → E, (∀ t, Integrable f (completedPrefix P t (h t))) →
      ∃ g : Ω → E, Measurable[P.lowPrimeInformation R] g ∧
        ∀ t : Cutoff, g =ᵐ[P.M t]
          (completedPrefix P t (h t))[f | P.lowPrimeInformation R]

end ShiftLimits.Coding.PrefixSpec

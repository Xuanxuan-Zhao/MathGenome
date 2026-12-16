import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Structure

open MeasureTheory
open scoped BigOperators ENNReal

namespace ShiftLimits.PastBitSpec

open ProcessSpec EntropySpec StructureSpec

noncomputable section

abbrev Realization := Path Circle × Path Circle

/-- The indicator coding of a Borel observation, as a path of bits. -/
def arcBits (D : Set Circle) : Path Circle → Path Bool :=
  symbolCoding (fun z => @decide (z ∈ D) (Classical.propDecidable _))

/-- The success probability of the bit at site i given the background. -/
def arcProbability (ν : ProbabilityMeasure Circle) (D : Set Circle)
    (i : ℤ) (p : Realization) : ℝ :=
  ((rotateLaw (p.1 i) ν : Measure Circle) D).toReal

/-- The event prescribing a finite pattern of the observation bits. -/
def patternEvent (D : Set Circle) (s : Finset ℤ) (a : ℤ → Bool) :
    Set Realization :=
  {p | ∀ j ∈ s, arcBits D (multiplyPaths p) j = a j}

abbrev backgroundField : MeasurableSpace Realization :=
  MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace (Path Circle))

abbrev arcBitsType := type_of% @arcBits
abbrev arcProbabilityType := type_of% @arcProbability

def arcBitsConditionallyIndependentStatement : Prop :=
  ∀ (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle) {D : Set Circle},
    MeasurableSet D → ∀ (s : Finset ℤ) (a : ℤ → Bool),
    let μ := (productRealization Y ν : Measure Realization)
    μ[(patternEvent D s a).indicator (1 : Realization → ℝ) | backgroundField]
      =ᵐ[μ] fun p => ∏ j ∈ s, if a j then arcProbability ν D j p
                              else 1 - arcProbability ν D j p

def arcBitCondExpGivenBackgroundAndOthersStatement : Prop :=
  ∀ (Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle) {D : Set Circle},
    MeasurableSet D → ∀ i : ℤ,
    let μ := (productRealization Y ν : Measure Realization)
    let E := {p : Realization | multiplyPaths p i ∈ D}
    μ[E.indicator (1 : Realization → ℝ) | backgroundField ⊔ otherField multiplyPaths i]
      =ᵐ[μ] arcProbability ν D i

def arcBitEntropyRateStatement : Prop :=
  ∀ {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle} {D : Set Circle},
    IsNoiseRepresentation X Y ν → MeasurableSet D →
    entropyRate (X.map (arcBits D)) =
      ∫ p, binaryEntropy (arcProbability ν D 0 p) ∂(productRealization Y ν : Measure Realization)

def arcProbabilityPastMeasurableStatement : Prop :=
  ∀ {X Y : ProcessLaw Circle} {ν : ProbabilityMeasure Circle} {D : Set Circle},
    IsNoiseRepresentation X Y ν → MeasurableSet D → ∀ i : ℤ,
    ∃ b : Realization → ℝ, Measurable[pastField (arcBits D ∘ multiplyPaths) i] b ∧
      arcProbability ν D i =ᵐ[(productRealization Y ν : Measure Realization)] b

end

end ShiftLimits.PastBitSpec

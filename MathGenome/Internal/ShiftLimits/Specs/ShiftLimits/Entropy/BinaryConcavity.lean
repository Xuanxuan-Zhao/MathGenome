import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Entropy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open MeasureTheory Set

namespace ShiftLimits.BinaryConcavitySpec

def continuousBinaryEntropyStatement : Prop :=
  Continuous EntropySpec.binaryEntropy

def binaryEntropyOneSubStatement : Prop :=
  ∀ t : ℝ, EntropySpec.binaryEntropy (1 - t) = EntropySpec.binaryEntropy t

def binaryEntropyMonotoneStatement : Prop :=
  MonotoneOn EntropySpec.binaryEntropy (Icc 0 (1 / 2))

def binaryEntropyQuadraticConcaveStatement : Prop :=
  ConcaveOn ℝ (Icc 0 1) fun t : ℝ =>
    EntropySpec.binaryEntropy t + (2 / Real.log 2) * t ^ 2

def binaryEntropyCondExpGapStatement : Prop :=
  ∀ {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω}, G ≤ m → ∀ {B : Ω → ℝ},
    AEMeasurable B μ → (∀ᵐ ω ∂μ, B ω ∈ Icc 0 1) →
    (2 / Real.log 2) * (∫ ω, (B ω - μ[B | G] ω) ^ 2 ∂μ) ≤
      (∫ ω, EntropySpec.binaryEntropy (μ[B | G] ω) ∂μ) -
        (∫ ω, EntropySpec.binaryEntropy (B ω) ∂μ)

def binaryEntropyCondExpEqualityStatement : Prop :=
  ∀ {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω}, G ≤ m → ∀ {B : Ω → ℝ},
    AEMeasurable B μ → (∀ᵐ ω ∂μ, B ω ∈ Icc 0 1) →
    (∫ ω, EntropySpec.binaryEntropy (μ[B | G] ω) ∂μ) =
      (∫ ω, EntropySpec.binaryEntropy (B ω) ∂μ) →
    ∃ C : Ω → ℝ, Measurable[G] C ∧ B =ᵐ[μ] C

end ShiftLimits.BinaryConcavitySpec

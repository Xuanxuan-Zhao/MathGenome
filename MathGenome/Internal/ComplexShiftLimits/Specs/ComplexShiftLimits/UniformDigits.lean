import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSampling

/-!
The binary-digit construction in the main paper, Appendix 5123–5131,
and in the companion, Appendix A 3624–3636.
-/

namespace Specs.ComplexShiftLimits.UniformDigits

open Set MeasureTheory ProbabilityTheory
open Specs.OrdinaryV89.ApSampling (unitLaw binaryDigit binaryValue uniformStream)
open scoped ENNReal

def dyadicConvention : Prop :=
  Specs.OrdinaryV89.ApSampling.dyadicConvention

def independentFairDigits : Prop :=
  Specs.OrdinaryV89.ApSampling.independentFairDigits

/-- A consistent finite specification gives a single bit at each of the
distinct positions in `positions`. -/
def finiteDigitPattern : Prop :=
  ∀ (positions : Finset ℕ) (bits : ℕ → Bool),
    MeasurableSet {x | ∀ n ∈ positions, binaryDigit n x = bits n} ∧
    unitLaw {x | ∀ n ∈ positions, binaryDigit n x = bits n} =
      (1 / 2 : ℝ≥0∞) ^ positions.card

def independentUniformStreams : Prop :=
  Specs.OrdinaryV89.ApSampling.independentUniformStreams

/-- Apply the same construction to a uniform random variable on a probability space. -/
def streamsOfUniform : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U : Ω → ℝ}, Measurable U → μ.map U = unitLaw →
    ∀ {ι : Type} (positions : ι × ℕ → ℕ), Function.Injective positions →
      (∀ i, Measurable (uniformStream positions i ∘ U)) ∧
      (∀ i ω, uniformStream positions i (U ω) ∈ Ico 0 1) ∧
      (∀ i, ∀ᵐ ω ∂μ, uniformStream positions i (U ω) =
        binaryValue (fun n => binaryDigit (positions (i, n)) (U ω))) ∧
      iIndepFun (fun i => uniformStream positions i ∘ U) μ ∧
      (∀ i, μ.map (uniformStream positions i ∘ U) = unitLaw)

end Specs.ComplexShiftLimits.UniformDigits

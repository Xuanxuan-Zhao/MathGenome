import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.UniformDigits

namespace Specs.ArithmeticShiftLaws.UniformStreams

open Set MeasureTheory ProbabilityTheory
open Specs.OrdinaryV89.ApSampling (unitLaw binaryDigit binaryValue uniformStream)
open scoped ENNReal

/-- The uniform real law is independent of the interval endpoint convention. -/
def intervalLaws : Prop :=
  unitLaw = volume.restrict (Ioo (0 : ℝ) 1) ∧
    unitLaw = volume.restrict (Icc (0 : ℝ) 1)

/-- The floor convention terminates at dyadic points, which a uniform input
avoids almost surely. -/
def dyadicConvention : Prop :=
  Specs.ComplexShiftLimits.UniformDigits.dyadicConvention ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {U : Ω → ℝ},
      Measurable U → μ.map U = unitLaw →
      ∀ᵐ ω ∂μ, U ω ∉ range (fun a : ℕ × ℤ => (a.2 : ℝ) / (2 : ℝ)^a.1)

/-- Specifying digits at any finite set of distinct positions gives the
corresponding fair binary pattern probability. -/
def finiteDigitPattern : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {U : Ω → ℝ},
    Measurable U → μ.map U = unitLaw →
    ∀ (positions : Finset ℕ) (bits : ℕ → Bool),
      MeasurableSet {ω | ∀ n ∈ positions, binaryDigit n (U ω) = bits n} ∧
      μ {ω | ∀ n ∈ positions, binaryDigit n (U ω) = bits n} =
        (1 / 2 : ℝ≥0∞) ^ positions.card

/-- The stream is the binary value of the selected digits, with the exceptional
value 1 replaced by 0. The replacement preserves the law. -/
def StreamLaws {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (U : Ω → ℝ)
    {ι : Type} (positions : ι × ℕ → ℕ) : Prop :=
  (∀ i, Measurable (uniformStream positions i ∘ U)) ∧
  (∀ i ω, uniformStream positions i (U ω) ∈ Ico 0 1) ∧
  (∀ i, ∀ᵐ ω ∂μ, uniformStream positions i (U ω) =
    binaryValue (fun n => binaryDigit (positions (i, n)) (U ω))) ∧
  iIndepFun (fun i => uniformStream positions i ∘ U) μ ∧
  (∀ i, μ.map (uniformStream positions i ∘ U) = unitLaw)

/-- Any choice of positions with no repetitions within or across streams works. -/
def streamsOfUniform : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U : Ω → ℝ}, Measurable U → μ.map U = unitLaw →
    ∀ {ι : Type} (positions : ι × ℕ → ℕ), Function.Injective positions →
      StreamLaws μ U positions

/-- A countable family can be drawn from one uniform input using disjoint
increasing subsequences. All raw binary values agree with the streams and
belong to the open unit interval on one common event of full measure. -/
def countableStreams : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {U : Ω → ℝ}, Measurable U → μ.map U = unitLaw →
    ∀ {ι : Type} [Countable ι], ∃ positions : ι × ℕ → ℕ,
      Function.Injective positions ∧ (∀ i, StrictMono (fun n => positions (i, n))) ∧
      StreamLaws μ U positions ∧
      ∀ᵐ ω ∂μ, ∀ i,
        uniformStream positions i (U ω) =
          binaryValue (fun n => binaryDigit (positions (i, n)) (U ω)) ∧
        uniformStream positions i (U ω) ∈ Ioo 0 1

end Specs.ArithmeticShiftLaws.UniformStreams

import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MeanProjection
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.InvariantData
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

open Filter Function MeasureTheory
open scoped Topology ComplexConjugate

namespace ArithmeticShiftLaws.DiffuseBase.Specs

/-- The lag identity in a stationary probability system with an ergodic observed
path factor. The phase is circle-valued and its first difference is invariant. -/
def LagIdentity : Prop :=
  ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure (ShiftLawSpec.Path E)} [IsProbabilityMeasure ν]
    {S : Ω → Ω} {X : Ω → ShiftLawSpec.Path E},
    MeasurePreserving S μ μ → MeasurePreserving X μ ν →
    Semiconj X S ShiftLimits.ProcessSpec.shift →
    Ergodic ShiftLimits.ProcessSpec.shift ν →
    ∀ (V : Ω → Circle), Measurable V →
    let A := InvariantDataSpec.multiplicativeDifference S V
    A ∘ S =ᵐ[μ] A →
    ∀ (f : ShiftLawSpec.Path E → ℂ), Measurable f →
    (∃ b : ℝ, ∀ x, ‖f x‖ ≤ b) →
    let Y := fun x => f (X x) * conj (V x : ℂ)
    ∀ l : ℕ,
      (∫ x, Y (S^[l] x) * conj (Y x) ∂μ) =
        (∫ y, f (ShiftLimits.ProcessSpec.shift^[l] y) * conj (f y) ∂ν) *
          (∫ x, (conj (A x : ℂ)) ^ l ∂μ)

/-- For a nonatomic probability law on the circle, the Cesàro means of the
squared moduli and moduli of the positive Fourier moments both tend to zero. -/
def FourierDecay : Prop :=
  ∀ (ρ : Measure Circle) [IsProbabilityMeasure ρ] [NullSingletonClass ρ],
    let c := fun l : ℕ => ∫ z, (z : ℂ) ^ l ∂ρ
    Tendsto (fun H : ℕ => (H : ℝ)⁻¹ *
      ∑ l ∈ Finset.range H, ‖c (l + 1)‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun H : ℕ => (H : ℝ)⁻¹ *
      ∑ l ∈ Finset.range H, ‖c (l + 1)‖) atTop (𝓝 0)

/-- The averages of the observation test against the conjugate phase tend to
zero in complex L² when the invariant first difference has nonatomic law. -/
def AverageZero : Prop :=
  ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure (ShiftLawSpec.Path E)} [IsProbabilityMeasure ν]
    {S : Ω → Ω} {X : Ω → ShiftLawSpec.Path E},
    MeasurePreserving S μ μ → MeasurePreserving X μ ν →
    Semiconj X S ShiftLimits.ProcessSpec.shift →
    Ergodic ShiftLimits.ProcessSpec.shift ν →
    ∀ (V : Ω → Circle), Measurable V →
    let A := InvariantDataSpec.multiplicativeDifference S V
    A ∘ S =ᵐ[μ] A → NullSingletonClass (μ.map A) →
    ∀ (f : ShiftLawSpec.Path E → ℂ), Measurable f →
    (∃ b : ℝ, ∀ x, ‖f x‖ ≤ b) →
    let Y := fun x => f (X x) * conj (V x : ℂ)
    ∃ hH : ∀ H, MemLp (birkhoffAverage ℂ S Y H) 2 μ,
      Tendsto (fun H => (hH H).toLp (birkhoffAverage ℂ S Y H)) atTop (𝓝 0)

end ArithmeticShiftLaws.DiffuseBase.Specs

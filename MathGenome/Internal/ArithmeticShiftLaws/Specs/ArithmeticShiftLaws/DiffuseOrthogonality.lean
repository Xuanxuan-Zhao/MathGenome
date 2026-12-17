import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DiffuseAverages

open Function MeasureTheory
open scoped ComplexConjugate

namespace ArithmeticShiftLaws.DiffuseOrthogonalitySpec

/-- Every bounded measurable test of an ergodic observed path is orthogonal to a
circle-valued phase whose positive-order difference is invariant and nonatomic. -/
def diffuseOrthogonality : Prop :=
  ∀ {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure (ShiftLawSpec.Path E)} [IsProbabilityMeasure ν]
    {S : Ω → Ω} {X : Ω → ShiftLawSpec.Path E},
    MeasurePreserving S μ μ → MeasurePreserving X μ ν →
    Semiconj X S ShiftLimits.ProcessSpec.shift →
    Ergodic ShiftLimits.ProcessSpec.shift ν →
    ∀ (V : Ω → Circle) (d : ℕ), Measurable V → 0 < d →
    DiffuseAveragesSpec.diffuseHighestDifference μ S d V →
    ∀ (f : ShiftLawSpec.Path E → ℂ), Measurable f →
    (∃ b : ℝ, ∀ y, ‖f y‖ ≤ b) →
    (∫ x, f (X x) * conj (V x : ℂ) ∂μ) = 0

end ArithmeticShiftLaws.DiffuseOrthogonalitySpec

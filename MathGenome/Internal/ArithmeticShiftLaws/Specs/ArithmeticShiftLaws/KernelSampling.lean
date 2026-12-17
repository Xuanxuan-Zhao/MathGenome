import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ProbabilitySampler
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ConditionalLaws

open Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace ArithmeticShiftLaws.KernelSamplingSpecs

open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

abbrev KernelSampling.{u, v, w} := ComplexShiftLimits.ProbabilitySampler.Specs.KernelSampling.{u, v, w}
abbrev BorelSubspaceSampling.{u, v, w} := ComplexShiftLimits.ProbabilitySampler.Specs.BorelSubspaceSampling.{u, v, w}

abbrev ConditionalLaw.{u, v, w} := ComplexShiftLimits.ConditionalLaws.Specs.ConditionalLaw.{u, v, w}
abbrev BorelSubspaceLaw.{u, v, w} := ComplexShiftLimits.ConditionalLaws.Specs.BorelSubspaceLaw.{u, v, w}
abbrev BoundedTestIdentity.{u, v, w} := ComplexShiftLimits.ConditionalLaws.Specs.BoundedTestIdentity.{u, v, w}
abbrev ConditionalExpectation.{u, v, w, z} := ComplexShiftLimits.ConditionalLaws.Specs.ConditionalExpectation.{u, v, w, z}
abbrev Uniqueness.{u, v, w} := ComplexShiftLimits.ConditionalLaws.Specs.Uniqueness.{u, v, w}
abbrev FibreConcentration.{u, v} := ComplexShiftLimits.ConditionalLaws.Specs.FibreConcentration.{u, v}

/-- The data may take values in an arbitrary measurable space. The law is a
kernel on the original alphabet, and admits the same interpretation after
replacing the observations by measurable versions. -/
def ConditionalLawOfAEMeasurableData : Prop :=
  ∀ {Ω V Y : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → V) (y : Ω → Y), AEMeasurable v μ → NullMeasurable y μ →
    ∃ (v₀ : Ω → V) (y₀ : Ω → Y), Measurable v₀ ∧ Measurable y₀ ∧
      (∀ᵐ x ∂μ, v x = v₀ x ∧ y x = y₀ x) ∧
      ∃ κ : Kernel V Y, IsMarkovKernel κ ∧
        Disintegrates μ v y κ ∧ Disintegrates μ v₀ y₀ κ

/-- Regular conditional law over a sub-σ-algebra of the ambient σ-algebra,
with its conditional expectation identity on bounded Borel tests. -/
def SubfieldConditionalLaw : Prop :=
  ∀ {Ω Y : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω), m ≤ mΩ → ∀ y : Ω → Y, @NullMeasurable Ω Y mΩ _ y μ →
    ∃ κ : @Kernel Ω Y m _, @IsMarkovKernel Ω Y m _ κ ∧
      @Disintegrates Ω Ω Y mΩ m _ μ id y κ ∧
      ∀ (f : Y → ℝ), Measurable f → (∃ C : ℝ, ∀ a, ‖f a‖ ≤ C) →
        (fun x => ∫ a, f a ∂κ x) =ᵐ[μ] μ[fun x => f (y x) | m]

/-- A prescribed measurable function of the observation is retained almost
surely when sampling its conditional law over that function's value. -/
def ObservationFibreConcentration : Prop :=
  ∀ {Ω V Y : Type*} [MeasurableSpace Ω] [MeasurableSpace V] [MeasurableSpace Y]
    [StandardBorelSpace V] [StandardBorelSpace Y] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (v : Ω → V) (y : Ω → Y) (g : Y → V) (κ : Kernel V Y) [IsMarkovKernel κ],
    AEMeasurable v μ → AEMeasurable y μ → Measurable g → (g ∘ y) =ᵐ[μ] v →
    Disintegrates μ v y κ →
    ∀ᵐ b ∂μ.map v, κ b (g ⁻¹' {b}) = 1

end ArithmeticShiftLaws.KernelSamplingSpecs

import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MeanProjection
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConditionalLaw

open Filter Function MeasureTheory ShiftLimits.ProcessSpec
open scoped Topology

namespace ArithmeticShiftLaws.MeanProjection.Specs

universe u v

abbrev UnitaryMeanProjection : Prop :=
  ComplexShiftLimits.MeanProjection.Specs.UnitaryMeanProjection.{u, v}

abbrev FixedSubspace : Prop :=
  ComplexShiftLimits.MeanProjection.Specs.FixedSubspace.{u}

abbrev ErgodicIffFixedConstants : Prop :=
  ComplexShiftLimits.MeanProjection.Specs.ErgodicIffFixedConstants.{u}

abbrev KoopmanMeanProjection : Prop :=
  ComplexShiftLimits.MeanProjection.Specs.KoopmanMeanProjection.{u}

open ComplexShiftLimits.MeanProjection.Specs (invariantFieldValue koopmanValue)

/-- The norm limit of the Koopman averages represents conditioning on the
field of events invariant modulo null sets. -/
def KoopmanMeanConditionalExpectation : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) (f : Lp ℂ 2 μ),
    ∃ p : Lp ℂ 2 μ,
      Tendsto (fun N => birkhoffAverage ℂ (koopmanValue hT) id N f) atTop (𝓝 p) ∧
      (p : Ω → ℂ) =ᵐ[μ] μ[(f : Ω → ℂ) | invariantFieldValue μ T]

/-- In a stationary path law the Cesàro averages of shifts converge in L²
to the class of the invariant conditional expectation. -/
def StationaryMeanConditionalExpectation : Prop :=
  ∀ {E : Type u} [MeasurableSpace E] (law : ProcessLaw E), Stationary law →
    ∀ (f : Path E → ℂ), MemLp f 2 (law : Measure (Path E)) →
      let μ : Measure (Path E) := law
      ∃ p : Lp ℂ 2 μ,
        ∃ hN : ∀ N, MemLp (birkhoffAverage ℂ shift f N) 2 μ,
          Tendsto (fun N => (hN N).toLp (birkhoffAverage ℂ shift f N)) atTop (𝓝 p) ∧
          (p : Path E → ℂ) =ᵐ[μ] μ[f | invariantFieldValue μ shift]

/-- On an extension of an ergodic probability system, conditioning a pulled-back
test on the extension's invariants gives its unconditional mean. -/
def ErgodicFactorConditionalExpectation : Prop :=
  ∀ {Ω : Type u} {Y : Type v} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Ω → Ω} {T : Y → Y} {X : Ω → Y},
    MeasurePreserving S μ μ → MeasurePreserving X μ ν → Semiconj X S T → Ergodic T ν →
    ∀ g : Y → ℂ, MemLp g 2 ν →
      μ[g ∘ X | invariantFieldValue μ S] =ᵐ[μ] Function.const Ω (∫ y, g y ∂ν)

/-- In a stationary joining, every bounded measurable test of the ergodic
observation path has constant expectation given the joint invariants. -/
def JoiningConditionalExpectation : Prop :=
  ∀ {A : Type u} {E : Type v} [MeasurableSpace A] [MeasurableSpace E]
    (joint : ProcessLaw (A × E)), Stationary joint →
    ConditionalLawSpec.isErgodicValue (secondProcessMarginal joint) →
    ∀ (g : Path E → ℂ) (b : ℝ), Measurable g → (∀ x, ‖g x‖ ≤ b) →
      let μ : Measure (Path (A × E)) := joint
      let ν : Measure (Path E) := secondProcessMarginal joint
      μ[(fun x => g (fun i => (x i).2)) | invariantFieldValue μ shift] =ᵐ[μ]
        Function.const (Path (A × E)) (∫ x, g x ∂ν)

end ArithmeticShiftLaws.MeanProjection.Specs

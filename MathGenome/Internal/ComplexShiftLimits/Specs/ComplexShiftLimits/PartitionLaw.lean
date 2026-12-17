import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Noise

open MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.PartitionLawSpec

open NoiseSpec
open ShiftLimits.ListsSpec (LengthSequence rankedLengths stickInputs stickLengths stickRemainder)

def measurableRankedStickLengthsStatement : Prop :=
  Measurable (fun v => rankedLengths (stickLengths v))

def measurablePartitionStepProductStatement.{u} : Prop :=
  NoiseSpec.measurableStepProductStatement.{u}

noncomputable def meanStickRemainderStatement : Prop :=
  ∀ k : ℕ, (∫ v, stickRemainder v k ∂(stickInputs : Measure (ℕ → ℝ))) = (1 / 2 : ℝ) ^ k

noncomputable def stickLengthsPositiveMassOneStatement : Prop :=
  ∀ᵐ v ∂(stickInputs : Measure (ℕ → ℝ)),
    (∀ i, 0 < stickLengths v i) ∧ (∑' i, stickLengths v i) = 1

noncomputable def poissonDirichletOnePartsStatement : Prop :=
  ∀ᵐ a ∂(poissonDirichletOne : Measure LengthSequence),
    (∀ i, a i ∈ Set.Ioc (0 : ℝ) 1) ∧ (∑' i, a i) = 1

noncomputable def rotateLawMemCircleNoiseStatement : Prop :=
  ∀ v ρ, ρ ∈ circleNoise → rotateLaw v ρ ∈ circleNoise

noncomputable def rotateTorusLawMemNoiseStatement : Prop :=
  ∀ (l : ℕ) (v : Torus l) ρ, ρ ∈ torusNoise l → rotateTorusLaw v ρ ∈ torusNoise l

noncomputable def zpowLawMemCircleNoiseStatement : Prop :=
  ∀ (b : ℤ) ρ, ρ ∈ circleNoise → ρ.map (fun z => z ^ b) ∈ circleNoise

noncomputable def zpowLawMemTorusNoiseStatement : Prop :=
  ∀ (l : ℕ) (b : ℤ) ρ, ρ ∈ torusNoise l → ρ.map (fun z => z ^ b) ∈ torusNoise l

end ComplexShiftLimits.PartitionLawSpec

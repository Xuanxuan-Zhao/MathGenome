import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseRepresentation

open MeasureTheory

namespace ComplexShiftLimits.NoiseRootsSpec

/-- The weak closure of the circle step-product laws consists of normalized Haar
and the positive-order uniform root lifts of represented laws with trivial stabilizer. -/
def classificationStatement : Prop :=
  ∀ ρ : ProbabilityMeasure Circle,
    ρ ∈ NoiseSpec.circleNoise ↔
      ρ = ShiftLimits.ProcessSpec.circleHaar ∨
        ∃ (m : ℕ+) (ν : ProbabilityMeasure Circle),
          NoiseDataSpec.IsRepresentedNoise ν ∧ NoiseSpec.stabilizer ν = {1} ∧
            ρ = NoiseSpec.liftLaw m ν

end ComplexShiftLimits.NoiseRootsSpec

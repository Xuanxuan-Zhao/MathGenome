import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Prediction.HarmonicDistance
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Moments

open MeasureTheory

namespace ShiftLimits.HarmonicsSpec

open ProcessSpec StructureSpec MomentsSpec

/-- The three equivalent tests for strong aperiodicity of a nonzero signed power. -/
def statement : Prop :=
  ∀ (f : Phase) (a : ℤ), a ≠ 0 →
    let erasedMeanVanishes :=
      ∀ X : ProcessLaw Circle, IsOrdinaryShiftLimit f.circleExtend X →
        siteConditionalExpectation (X : Measure (Path Circle)) {i | i ≠ 0} id 0
          (fun z : Circle ↦ (z : ℂ) ^ a) =ᵐ[(X : Measure (Path Circle))] 0
    let noiseMomentVanishes :=
      ∀ (X Y : ProcessLaw Circle) (ν : ProbabilityMeasure Circle),
        IsOrdinaryShiftLimit f.circleExtend X →
        IsNoiseRepresentation X Y ν → fourierMoment ν a = 0
    (OrdinaryV89.D (f ^ a).toArithmeticSequence ↔ erasedMeanVanishes) ∧
      (erasedMeanVanishes ↔ noiseMomentVanishes)

end ShiftLimits.HarmonicsSpec

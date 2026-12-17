import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ComplexNecessity
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Prediction

open MeasureTheory

namespace ComplexShiftLimits.PredictionLimitsSpec

open ShiftSpec (Positive Path ProcessLaw IsCompletelyMultiplicative IsOrdinaryShiftLimitAlong)
open ComplexModelSpec ComplexNecessitySpec
open ComplexAsMaskSpec (fixedNoise radialHaarJointLaw)
open RadialSpec (radialDensity)
open PredictionSpec (ZeroPrediction RootedPrediction haarK)
open EntropySpec (processEntropy)
open MaskPredictionSpec (Conclusions)

/-- Theorem E for the ordinary shift limit of one fixed completely multiplicative
function. The conditional laws use the background of the model of that limit. -/
def predictionLimitsStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (ν : ProcessLaw ℂ),
    IsCompletelyMultiplicative f → IsOrdinaryShiftLimitAlong f N ν →
    (ν = zeroComplexLaw ∧ ZeroPrediction) ∨
    (ν ≠ zeroComplexLaw ∧
      let B := badPrimeSet f
      let a := goodPrimeLogs f
      (ν : Measure (Path ℂ)).real {x | x 0 ≠ 0} = radialDensity B ∧
      ∃ ℓ phase,
        IsAdmissibleComplexModel (.nonzero B a ℓ phase) ∧
        ν = complexModelLaw (.nonzero B a ℓ phase) ∧
        match phase with
        | .haar =>
            Conclusions ((radialHaarJointLaw B a ℓ).map MaskPredictionSpec.haarPath)
              (haarK B a ℓ) ν ∧
            0 < radialDensity B ∧ processEntropy ν = ⊤
        | .fixed r χ w t η =>
            RootedPrediction B a ℓ χ w r fixedNoise (.fixed t η) ν
        | .moving r χ w d β ρ =>
            RootedPrediction B a ℓ χ w r ρ (.moving d β) ν)

end ComplexShiftLimits.PredictionLimitsSpec

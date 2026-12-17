import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PredictionLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Prediction

namespace ComplexShiftLimits

open ComplexModelSpec (zeroComplexLaw IsAdmissibleComplexModel)
open ComplexNecessitySpec (badPrimeSet goodPrimeLogs)
open PredictionLimitsSpec (predictionLimitsStatement)

theorem predictionLimits : predictionLimitsStatement := by
  intro f N ν hf hlim
  by_cases hzero : ν = zeroComplexLaw
  · exact Or.inl ⟨hzero, prediction .zero trivial⟩
  · obtain ⟨hradial, hlive, _, ℓ, phase, _, _, _, _, hphase, _, _, _, hν⟩ :=
      complexNecessity f N ν hf hlim hzero
    have hadm : IsAdmissibleComplexModel (.nonzero (badPrimeSet f) (goodPrimeLogs f) ℓ phase) :=
      ⟨hradial, hphase⟩
    refine Or.inr ⟨hzero, hlive, ℓ, phase, hadm, hν, ?_⟩
    rw [hν]
    cases phase <;> exact prediction (.nonzero (badPrimeSet f) (goodPrimeLogs f) ℓ _) hadm

end ComplexShiftLimits

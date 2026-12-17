import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PrimeStepBound
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.PrimeSteps
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffinePrimeWeight

namespace ComplexShiftLimits.Companion.PrimeStepBound

open PrimeStepBoundSpec

theorem primeSteps : primeStepsStatement :=
  ShiftLimits.Coding.PrimeSteps.primeSteps

theorem uniformPrimeWeight : uniformPrimeWeightStatement :=
  OrdinaryV89.AffinePrimeWeight.uniformBound

end ComplexShiftLimits.Companion.PrimeStepBound

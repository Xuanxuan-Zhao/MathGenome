import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.ClPascal
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PascalOrbits

namespace ShiftLimits.Classical.ClPascal

theorem continuousStep : ClPascalSpec.continuousStep :=
  OrdinaryV89.PascalOrbits.continuousStep

theorem continuousObservable : ClPascalSpec.continuousObservable :=
  OrdinaryV89.PascalOrbits.continuousObservable

theorem realizesPolynomial : ClPascalSpec.realizesPolynomial :=
  OrdinaryV89.PascalOrbits.realizesPolynomial

theorem iterateDistanceBound : ClPascalSpec.iterateDistanceBound :=
  OrdinaryV89.PascalOrbits.iterateDistanceBound

theorem orbitNetBound : ClPascalSpec.orbitNetBound :=
  OrdinaryV89.PascalOrbits.orbitNetBound

theorem zeroEntropy : ClPascalSpec.zeroEntropy :=
  OrdinaryV89.PascalOrbits.zeroEntropy

end ShiftLimits.Classical.ClPascal

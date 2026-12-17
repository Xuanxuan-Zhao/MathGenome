import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Entropy

namespace ComplexShiftLimits

noncomputable section

abbrev processEntropy := @EntropySpec.processEntropy
abbrev entropyRate := @EntropySpec.entropyRate
abbrev conditionalEntropyBits := @EntropySpec.conditionalEntropyBits
abbrev pointInformation := @EntropySpec.pointInformation
abbrev atomicEntropy := @EntropySpec.atomicEntropy

abbrev completedField := @EntropySpec.completedField
abbrev completedLaw := @EntropySpec.completedLaw
abbrev observedField := @EntropySpec.observedField
abbrev remotePast := @EntropySpec.remotePast
abbrev remoteFuture := @EntropySpec.remoteFuture
abbrev twoSidedTail := @EntropySpec.twoSidedTail

abbrev FieldHasZeroEntropy := @EntropySpec.FieldHasZeroEntropy
abbrev IsZeroEntropyFactor := @EntropySpec.IsZeroEntropyFactor
abbrev IsPinskerField := @EntropySpec.IsPinskerField

abbrev kernelField := @EntropySpec.kernelField
abbrev IsConditionalLaw := @EntropySpec.IsConditionalLaw
abbrev finiteKernelProduct := @EntropySpec.finiteKernelProduct
abbrev RecoveryHypotheses := @EntropySpec.RecoveryHypotheses

end
end ComplexShiftLimits

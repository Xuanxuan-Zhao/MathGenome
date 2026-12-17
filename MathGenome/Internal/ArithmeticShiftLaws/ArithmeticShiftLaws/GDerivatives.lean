import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GDerivatives
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GColumnKernels
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ColumnDerivatives

namespace ArithmeticShiftLaws.GDerivatives

open LocalUniformity.Eisenstein ComplexShiftLimits.Companion Set

theorem weightedProfile : GDerivativesSpec.weightedProfileStatement :=
  ColumnDerivatives.weightedProfile

theorem profileBounds : GDerivativesSpec.profileBoundsStatement :=
  ColumnDerivatives.profileBounds

theorem kernelBounds : GDerivativesSpec.kernelBoundsStatement := by
  intro I Φ f CΦ h n
  obtain ⟨K, hK, first, second⟩ := ColumnDerivatives.kernelBounds I Φ f CΦ h n
  refine ⟨K, hK, ?_, ?_⟩
  · intro A hA W B hSmooth hSupport hB hW
    change HasCjBound n univ (GColumnKernels.firstKernel f W A) (K * B ^ 2)
    exact first A hA W B hSmooth hSupport hB hW
  · intro A hA scale hScale U B hSmooth hSupport hB hU
    change HasCjBound n univ (GColumnKernels.secondKernel f U A scale) (K * B ^ 2)
    exact second A hA scale hScale U B hSmooth hSupport hB hU

end ArithmeticShiftLaws.GDerivatives

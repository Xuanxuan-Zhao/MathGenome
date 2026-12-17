import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.PosteriorDispersion
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Dispersion

namespace ComplexShiftLimits.Companion.PosteriorDispersion

theorem dispersion : PosteriorDispersionSpec.dispersionStatement :=
  ShiftLimits.Coding.dispersion

end ComplexShiftLimits.Companion.PosteriorDispersion

import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.StripInput
import MathGenome.LocalUniformity

namespace ComplexShiftLimits.Companion.StripInput

/-- The common zero-free strip for primitive Dirichlet L-functions. -/
theorem nonvanishing : StripInputSpec.nonvanishingStatement :=
  LocalUniformity.Eisenstein.FixedStrip.nonvanishing

end ComplexShiftLimits.Companion.StripInput

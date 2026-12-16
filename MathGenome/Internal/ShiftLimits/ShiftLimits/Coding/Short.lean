import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Short
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineShort

namespace ShiftLimits.Coding.Short

/-- Short windows under the dilation-test projection, Lemma 27.2. -/
theorem short_windows : ShortSpec.shortWindowsStatement :=
  OrdinaryV89.AffineShort.short_windows

end ShiftLimits.Coding.Short

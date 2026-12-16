import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Band
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineBand

namespace ShiftLimits.Coding

/-- The two prime scales give a uniform lower bound for the short-window norms
of the original first reading. -/
theorem band : BandSpec.bandStatement :=
  OrdinaryV89.AffineBand.band

end ShiftLimits.Coding

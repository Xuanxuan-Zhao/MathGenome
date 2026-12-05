import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.MassStopping
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.TimeFrequency.SizeStopping
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.MassAndSizeStopping

namespace FourierAN06.TimeFrequency

/-- The mass and size stopping lemma for finite tile collections. -/
theorem massAndSizeStopping : Specs.FourierAN06.TimeFrequency.MassAndSizeStopping :=
  ⟨mass_stopping, sizeStopping⟩

end FourierAN06.TimeFrequency

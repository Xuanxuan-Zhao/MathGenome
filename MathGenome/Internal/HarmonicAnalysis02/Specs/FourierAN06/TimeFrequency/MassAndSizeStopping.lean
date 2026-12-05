import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.MassStopping
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.SizeStopping

namespace Specs.FourierAN06.TimeFrequency

/-- Lemma 8.10 (AN06-C01-07). The density and size thresholds have separate
tree selections and packing estimates. -/
def MassAndSizeStopping : Prop :=
  MassStopping ∧ SizeStopping

end Specs.FourierAN06.TimeFrequency

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Spatial
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C02_01

namespace FourVolumes.EQ01.C02_01

/-- The pointwise equation is equivalent to testing against all interior probes. -/
theorem classicalTesting : Spec.classicalTestingType :=
  P201.InteriorTesting.classicalTesting

end FourVolumes.EQ01.C02_01

import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C04_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.HeatExpansion
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.WaveExpansion
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Box

namespace FourVolumes.EQ01.C04_10

/-- Three ways to sum separated solutions (EQ01-C04-10). -/
theorem separatedSolutions : Spec.separatedSolutions :=
  ⟨HeatExpansion.heatSeries, WaveExpansion.waveExpansion,
   Box.dirichlet, Box.series, Box.interval, Box.doubleSine⟩

end FourVolumes.EQ01.C04_10

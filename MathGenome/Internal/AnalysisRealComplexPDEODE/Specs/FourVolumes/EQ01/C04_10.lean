import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HeatExpansion
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.WaveExpansion
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Box

namespace FourVolumes.EQ01.C04_10.Spec

/-- EQ01-C04-10. The evolution problems quantify independently over all
Dirichlet bases and positive time horizons. For the box, the first
coordinate is normal to the prescribed face. -/
def separatedSolutions : Prop :=
  HeatExpansion.Spec.HeatSeries ∧
  WaveExpansion.Spec.WaveExpansion ∧
  Box.Spec.dirichlet ∧ Box.Spec.series ∧ Box.Spec.interval ∧ Box.Spec.doubleSine

end FourVolumes.EQ01.C04_10.Spec

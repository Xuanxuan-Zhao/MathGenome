import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_13
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.EllipticOrder
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ParabolicOrder
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.HarmonicMaximum
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.StrongExtrema

namespace FourVolumes.EQ01.C05_13

theorem weakComparisonAndStrongMaximum : Spec.weakComparisonAndStrongMaximum :=
  ⟨EllipticOrder.comparison, ParabolicOrder.comparison,
    HarmonicMaximum.strongMaximum, StrongExtrema.componentMaximum,
    StrongExtrema.sharpness⟩

end FourVolumes.EQ01.C05_13

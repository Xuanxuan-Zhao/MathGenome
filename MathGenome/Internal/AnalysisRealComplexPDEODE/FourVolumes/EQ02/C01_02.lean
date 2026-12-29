import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C01_02
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.JetReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Clock
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Slope

namespace FourVolumes.EQ02.C01_02
universe u v

theorem jetReduction : Jet.Reduction.{u} := Jet.reduction

theorem augmentedSystem : Clock.Correspondence.{u,v} := Clock.correspondence

theorem implicitSlope : SlopeSpec.localSlope := Slope.localSlope

theorem branching : SlopeSpec.branching := Slope.branching

end FourVolumes.EQ02.C01_02

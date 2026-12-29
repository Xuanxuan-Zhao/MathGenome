import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.JetReduction
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Clock
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Slope

namespace FourVolumes.EQ02.C01_02Spec
universe u v

/-- Order n+1, including the initial jet and correspondence on extensions. -/
def jetReduction : Prop := Jet.Reduction.{u}

/-- Carry absolute time and a constant parameter in the elapsed-time state. -/
def augmentedSystem : Prop := Clock.Correspondence.{u,v}

/-- A continuous, locally unique root in the slope variable. -/
def implicitSlope : Prop := SlopeSpec.localSlope

/-- The square-root slope admits two paths through the origin. -/
def branching : Prop := SlopeSpec.branching

end FourVolumes.EQ02.C01_02Spec

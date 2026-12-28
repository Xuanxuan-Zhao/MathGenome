import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.MaximumSupports
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ClarkeChain

namespace FourVolumeAnalysis.AN17

/-- Proposition 9.7. The two clauses quantify independently over their domains. -/
def finiteMaximaAndSmoothCompositionsStatement.{v} : Prop :=
  maximumSupportsStatement.{v} ∧ clarkeChainStatement

end FourVolumeAnalysis.AN17

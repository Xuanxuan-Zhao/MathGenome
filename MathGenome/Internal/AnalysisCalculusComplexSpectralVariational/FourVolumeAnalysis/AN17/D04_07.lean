import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_07
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MaximumSupports
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ClarkeChain

namespace FourVolumeAnalysis.AN17

theorem finiteMaximaAndSmoothCompositions.{v} :
    finiteMaximaAndSmoothCompositionsStatement.{v} :=
  ⟨maximumSupports.{v}, clarkeChain⟩

end FourVolumeAnalysis.AN17

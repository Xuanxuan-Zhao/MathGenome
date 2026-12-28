import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Defects

open Filter
namespace FourVolumeAnalysis.Nevanlinna.Expected

def transGrowth : Prop := ∀ F : Map, TranscendentalMeromorphic F →
  Tendsto (fun r : ℝ => characteristic F r / Real.log r) atTop atTop

end FourVolumeAnalysis.Nevanlinna.Expected

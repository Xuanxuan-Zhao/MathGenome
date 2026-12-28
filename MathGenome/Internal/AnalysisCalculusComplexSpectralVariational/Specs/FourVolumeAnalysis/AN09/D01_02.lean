import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Shift
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.BoundedEssential

namespace FourVolumeAnalysis.AN09.ShiftSpec
open BoundedEssential.Spec

def shiftFredholmSpectra : Prop :=
  essentialSpectrumValue forwardShift = {z : ℂ | ‖z‖ = 1} ∧
  weylSpectrumValue forwardShift = {z : ℂ | ‖z‖ ≤ 1}

end FourVolumeAnalysis.AN09.ShiftSpec

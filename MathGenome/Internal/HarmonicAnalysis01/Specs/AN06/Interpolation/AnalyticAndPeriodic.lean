import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.AnalyticFamilies
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.PeriodicHausdorffYoung

universe u v

namespace Specs.AN06.Interpolation

/-- AN06-C04-07. Analytic-family interpolation with its finite-input-exponent
extension, and the sharp Hausdorff–Young inequality on the probability torus. -/
def AnalyticAndPeriodic : Prop :=
  AnalyticFamilyInterpolation.{u, v} ∧
    (_root_.AN06.Fourier.PeriodicHausdorffYoungSpec.Bound ∧
      _root_.AN06.Fourier.PeriodicHausdorffYoungSpec.Sharp)

end Specs.AN06.Interpolation

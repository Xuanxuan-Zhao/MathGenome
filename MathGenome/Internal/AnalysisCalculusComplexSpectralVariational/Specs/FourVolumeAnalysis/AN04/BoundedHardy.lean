import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_01

open MeasureTheory
open scoped ENNReal

namespace FourVolumeAnalysis.AN04.BoundedHardySpec
open HardySpec

def limits : Prop :=
  ∀ f ∈ HInf,
    (∀ᵐ t ∂dm, NTLimit f t (HardySpec.star f t)) ∧
    MemLp (HardySpec.star f) ∞ dm ∧
    boundaryNorm ∞ (HardySpec.star f) = ENNReal.ofReal (hInfNorm f) ∧
    ∀ q : ℝ, 0 < q → radialLpConvergence q f (HardySpec.star f)

end FourVolumeAnalysis.AN04.BoundedHardySpec

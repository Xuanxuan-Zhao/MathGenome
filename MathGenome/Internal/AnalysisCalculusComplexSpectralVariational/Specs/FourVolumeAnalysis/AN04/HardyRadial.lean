import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HardyPower

open MeasureTheory
namespace FourVolumeAnalysis.AN04.HardyRadialSpec
open HardySpec

def radialLimits : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 →
    radialLpConvergence p f (HardySpec.star f) ∧
    boundaryNorm (ENNReal.ofReal p) (HardySpec.star f) = ENNReal.ofReal (hpNorm p f)

end FourVolumeAnalysis.AN04.HardyRadialSpec

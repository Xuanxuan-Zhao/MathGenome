import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BoundedHardy

open MeasureTheory
namespace FourVolumeAnalysis.AN04.D01_06Spec
open HardySpec

/-- The same radial representative works for all applicable exponents.
The convergence predicate includes membership in the boundary Lᵖ space. -/
def boundaryLimits : Prop :=
  (∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p →
    (∀ᵐ t ∂dm, NTLimit f t (HardySpec.star f t)) ∧
    radialLpConvergence p f (HardySpec.star f) ∧
    boundaryNorm (ENNReal.ofReal p) (HardySpec.star f) = ENNReal.ofReal (hpNorm p f) ∧
    (f ≠ 0 → Integrable (fun t => Real.log ‖HardySpec.star f t‖) dm ∧
      ∀ᵐ t ∂dm, HardySpec.star f t ≠ 0)) ∧
  BoundedHardySpec.limits

end FourVolumeAnalysis.AN04.D01_06Spec

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_05

open MeasureTheory
namespace FourVolumeAnalysis.AN04.HardyPowerSpec
open HardySpec BlaschkeZerosSpec

def powerLimits : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 →
    ∃ (L : ℂ → ℂ) (H : Disk → ℂ), DifferentiableOn ℂ L disk ∧
      (∀ z ∈ disk, extend f z = B f z * Complex.exp (L z)) ∧
      (∀ z : Disk, H z = Complex.exp ((p : ℂ) / 2 * L z)) ∧
      H ∈ Hp 2 ∧ (∀ z, H z ≠ 0) ∧
      (∀ z ∈ disk, ‖extend f z‖ ^ p = ‖B f z‖ ^ p * ‖extend H z‖ ^ 2) ∧
      Measurable (HardySpec.star f) ∧
      (∀ᵐ t ∂dm, NTLimit f t (HardySpec.star f t) ∧
        NTLimit H t (HardySpec.star H t) ∧
        ‖HardySpec.star f t‖ ^ p = ‖HardySpec.star H t‖ ^ 2 ∧ HardySpec.star f t ≠ 0) ∧
      Integrable (fun t => Real.log ‖HardySpec.star f t‖) dm

end FourVolumeAnalysis.AN04.HardyPowerSpec

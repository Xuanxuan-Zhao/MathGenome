import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BlaschkeProduct
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_02

namespace FourVolumeAnalysis.AN04.BlaschkeDivisionSpec
open HardySpec BlaschkeZerosSpec

def division : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 →
    ∃ g : Disk → ℂ, g ∈ Hp p ∧ (∀ z, g z ≠ 0) ∧
      (∀ z ∈ disk, extend f z = B f z * extend g z) ∧
      (∀ z ∈ disk, B f z ≠ 0 → extend g z = extend f z / B f z) ∧
      hpNorm p g = hpNorm p f

end FourVolumeAnalysis.AN04.BlaschkeDivisionSpec

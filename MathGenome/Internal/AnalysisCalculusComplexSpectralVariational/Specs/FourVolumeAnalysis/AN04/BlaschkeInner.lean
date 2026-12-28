import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BlaschkeZeros
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.H2Limits

open MeasureTheory
open ExpandedFA.PartIV.HardyDiskSpec (H2 IsInner eval boundary)

namespace FourVolumeAnalysis.AN04.BlaschkeInnerSpec
open HardySpec BlaschkeZerosSpec

def innerProductLimits : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 →
    (∀ z ∈ disk, ‖B f z‖ ≤ 1) ∧
    ∃ b : H2, IsInner b ∧ Set.EqOn (eval b) (B f) disk ∧
      ∀ᵐ t ∂dm, HardySpec.star (fun z : Disk => B f z) t = boundary b t ∧
        NTLimit (fun z : Disk => B f z) t (boundary b t) ∧ ‖boundary b t‖ = 1

end FourVolumeAnalysis.AN04.BlaschkeInnerSpec

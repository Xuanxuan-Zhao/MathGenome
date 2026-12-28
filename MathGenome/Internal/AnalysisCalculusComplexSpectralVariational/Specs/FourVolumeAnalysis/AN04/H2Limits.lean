import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_04

open MeasureTheory
open scoped Real
open ExpandedFA.PartIV.HardyDiskSpec (H2 eval boundary)

namespace FourVolumeAnalysis.AN04.H2LimitsSpec
open HardySpec

def limits : Prop :=
  ∀ f ∈ Hp 2, ∃ b : H2,
    (∀ z : Disk, f z = eval b z) ∧
    (∀ a, RadialParsevalSpec.Represents f a →
      HasSum (fun n : ℕ => a n • fourierLp (T := 2 * π) 2 (n : ℤ)) (boundary b)) ∧
    (∀ᵐ t ∂dm, HardySpec.star f t = boundary b t ∧ NTLimit f t (HardySpec.star f t)) ∧
    (f ≠ 0 → (∀ᵐ t ∂dm, HardySpec.star f t ≠ 0) ∧
      Integrable (fun t => Real.log ‖HardySpec.star f t‖) dm)

end FourVolumeAnalysis.AN04.H2LimitsSpec

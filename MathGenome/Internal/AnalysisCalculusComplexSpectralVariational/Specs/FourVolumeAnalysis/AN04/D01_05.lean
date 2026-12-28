import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BlaschkeDivision
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.BlaschkeInner

namespace Specs.FourVolumeAnalysis.AN04.D01_05
open _root_.FourVolumeAnalysis.AN04
open HardySpec BlaschkeZerosSpec
open ExpandedFA.PartIV.BlaschkeProducts (factor)
open MeasureTheory

def blaschkeDivision : Prop :=
  ∀ {p : ℝ} {f : Disk → ℂ}, f ∈ Hp p → f ≠ 0 →
    Countable (Occurrence f) ∧
    Summable (fun j : {i : Occurrence f // point i ≠ 0} => 1 - ‖point j.val‖) ∧
    (∀ z ∈ disk, B f z = z ^ (analyticOrderAt (extend f) 0).toNat *
      ∏' j : {i : Occurrence f // point i ≠ 0}, factor (point j.val) z) ∧
    DifferentiableOn ℂ (B f) disk ∧
    (∀ z ∈ disk, analyticOrderAt (B f) z = analyticOrderAt (extend f) z) ∧
    (∀ z ∈ disk, ‖B f z‖ ≤ 1) ∧
    (∀ᵐ t ∂dm, ∃ w : ℂ, NTLimit (fun z : Disk => B f z) t w ∧ ‖w‖ = 1) ∧
    ∃ g : Disk → ℂ, g ∈ Hp p ∧ (∀ z, g z ≠ 0) ∧
      (∀ z ∈ disk, extend f z = B f z * extend g z) ∧
      (∀ z ∈ disk, B f z ≠ 0 → extend g z = extend f z / B f z) ∧
      hpNorm p g = hpNorm p f

end Specs.FourVolumeAnalysis.AN04.D01_05

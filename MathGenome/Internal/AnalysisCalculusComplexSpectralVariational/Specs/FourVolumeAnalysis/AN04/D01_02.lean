import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.MeanComparison

open FourVolumeAnalysis.AN04.HardySpec
namespace Specs.FourVolumeAnalysis.AN04.D01_02

def submean : Prop :=
  ∀ {f : Disk → ℂ} {p : ℝ}, holomorphic f → 0 < p →
    D12Complex.CircleSubmeanOn disk (fun z => ‖extend f z‖ ^ p)

def monotoneOn_Mp : Prop :=
  ∀ {f : Disk → ℂ} {p : ℝ}, holomorphic f → 0 < p →
    MonotoneOn (Mp p f) (Set.Ico 0 1)

end Specs.FourVolumeAnalysis.AN04.D01_02

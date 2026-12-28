import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.SmallPExample

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal
namespace FourVolumeAnalysis.AN04.EndpointSpec
open HardySpec

def S (z : ℂ) := Complex.exp (-((1 + z) / (1 - z)))
abbrev innerDisk : Disk → ℂ := fun z => S z

def endpoints : Prop :=
  SmallPExampleSpec.mem_Hp ∧ SmallPExampleSpec.boundary_ae ∧
  SmallPExampleSpec.not_integrable ∧
  innerDisk ∈ HInf ∧ (∀ z : Disk, ‖innerDisk z‖ ≤ 1) ∧
  (∀ t : HardySpec.Circle, η t ≠ 1 →
    ContinuousAt S (η t) ∧ NTLimit innerDisk t (S (η t)) ∧ ‖S (η t)‖ = 1) ∧
  (∀ᵐ t ∂dm, NTLimit innerDisk t (HardySpec.star innerDisk t) ∧
    ‖HardySpec.star innerDisk t‖ = 1) ∧
  MemLp (HardySpec.star innerDisk) ∞ dm ∧
  (∀ r ∈ Set.Ioo (0 : ℝ) 1, MemLp (radial innerDisk r) ∞ dm) ∧
  (∀ r ∈ Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - ‖S r‖) ≤
    boundaryNorm ∞ (radial innerDisk r - HardySpec.star innerDisk)) ∧
  Tendsto (fun r : ℝ => 1 - ‖S r‖) (𝓝[<] 1) (𝓝 1) ∧
  ¬ Tendsto (fun r => boundaryNorm ∞ (radial innerDisk r - HardySpec.star innerDisk))
    (𝓝[<] 1) (𝓝 0)

end FourVolumeAnalysis.AN04.EndpointSpec

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_01

open MeasureTheory
namespace FourVolumeAnalysis.AN04.SmallPExampleSpec
open HardySpec

def mem_Hp : Prop :=
  ∀ p : ℝ, 0 < p → p < 1 → (fun z : Disk => (1 - (z : ℂ))⁻¹) ∈ Hp p

def boundary : Prop :=
  ∀ t : HardySpec.Circle, η t ≠ 1 →
    NTLimit (fun z : Disk => (1 - (z : ℂ))⁻¹) t (1 - η t)⁻¹

def boundary_ae : Prop :=
  ∀ᵐ t ∂dm, NTLimit (fun z : Disk => (1 - (z : ℂ))⁻¹) t (1 - η t)⁻¹ ∧
    HardySpec.star (fun z : Disk => (1 - (z : ℂ))⁻¹) t = (1 - η t)⁻¹

def not_integrable : Prop :=
  ¬ Integrable (fun t => (1 - η t)⁻¹) dm

end FourVolumeAnalysis.AN04.SmallPExampleSpec

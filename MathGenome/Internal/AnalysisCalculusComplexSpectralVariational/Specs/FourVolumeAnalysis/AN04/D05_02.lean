import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Univalent

namespace Specs.FourVolumeAnalysis.AN04.D05_02
open _root_.FourVolumeAnalysis.AN04 _root_.D12Complex

def omittedValue_type : Prop :=
  ∀ (f : ℂ → ℂ), NormalizedUnivalent f → ∀ w : ℂ, w ∉ f '' unitDisk →
    w ≠ 0 ∧ NormalizedUnivalent (fun z => f z / (1 - f z / w)) ∧
    secondCoefficient (fun z => f z / (1 - f z / w)) = secondCoefficient f + 1 / w ∧
    1 / 4 ≤ ‖w‖

def quarterTheorem_type : Prop :=
  ∀ (f : ℂ → ℂ), NormalizedUnivalent f →
    ‖secondCoefficient f‖ ≤ 2 ∧ {w : ℂ | ‖w‖ < 1 / 4} ⊆ f '' unitDisk ∧
    (‖secondCoefficient f‖ = 2 ↔
      ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ unitDisk, f z = z / (1 - c*z)^2)

def rotations_type : Prop :=
  ∀ c : ℂ, ‖c‖ = 1 → NormalizedUnivalent (fun z => z / (1 - c*z)^2) ∧
    ‖secondCoefficient (fun z => z / (1 - c*z)^2)‖ = 2

def sharpness_type : Prop :=
  let k := fun z : ℂ => z / (1 - z)^2
  NormalizedUnivalent k ∧ secondCoefficient k = 2 ∧ (-1 / 4 : ℂ) ∉ k '' unitDisk ∧
    ∀ r : ℝ, 1 / 4 < r → ¬ {w : ℂ | ‖w‖ < r} ⊆ k '' unitDisk

end Specs.FourVolumeAnalysis.AN04.D05_02

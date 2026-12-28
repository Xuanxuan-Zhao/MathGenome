import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Univalent

namespace Specs.FourVolumeAnalysis.AN04.Distortion
open _root_.FourVolumeAnalysis.AN04 _root_.D12Complex

def preSchwarzian_type : Prop :=
  ∀ f : ℂ → ℂ, NormalizedUnivalent f → ∀ a ∈ unitDisk,
    ‖(1 - (‖a‖ : ℂ)^2) * deriv (deriv f) a / (2 * deriv f a) - star a‖ ≤ 2

def distortion_type : Prop :=
  ∀ f : ℂ → ℂ, NormalizedUnivalent f → ∀ z ∈ unitDisk,
    (1 - ‖z‖) / (1 + ‖z‖)^3 ≤ ‖deriv f z‖ ∧
    ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖)^3

end Specs.FourVolumeAnalysis.AN04.Distortion

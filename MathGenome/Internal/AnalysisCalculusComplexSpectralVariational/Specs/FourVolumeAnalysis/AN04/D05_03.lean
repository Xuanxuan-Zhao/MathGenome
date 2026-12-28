import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Univalent

namespace Specs.FourVolumeAnalysis.AN04.D05_03
open _root_.FourVolumeAnalysis.AN04

def growthDistortion_type : Prop :=
  ∀ f : ℂ → ℂ, NormalizedUnivalent f → ∀ (z : ℂ) (r : ℝ), ‖z‖ = r → r < 1 →
    (1 - r) / (1 + r)^3 ≤ ‖deriv f z‖ ∧ ‖deriv f z‖ ≤ (1 + r) / (1 - r)^3 ∧
    r / (1 + r)^2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ r / (1 - r)^2

def sharpness_type : Prop :=
  let k := fun z : ℂ => z / (1 - z)^2
  NormalizedUnivalent k ∧ ∀ r : ℝ, 0 ≤ r → r < 1 →
    ‖(r : ℂ)‖ = r ∧ ‖-(r : ℂ)‖ = r ∧
    ‖deriv k (-r)‖ = (1 - r) / (1 + r)^3 ∧
    ‖deriv k r‖ = (1 + r) / (1 - r)^3 ∧
    ‖k (-r)‖ = r / (1 + r)^2 ∧ ‖k r‖ = r / (1 - r)^2

end Specs.FourVolumeAnalysis.AN04.D05_03

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Univalent

namespace Specs.FourVolumeAnalysis.AN04.LowerGrowth
open _root_.FourVolumeAnalysis.AN04 _root_.D12Complex

/-- The lower growth bound on every circle in the unit disk, including zero. -/
def lowerGrowth_type : Prop :=
  ∀ f : ℂ → ℂ, NormalizedUnivalent f → ∀ z ∈ unitDisk,
    ‖z‖ / (1 + ‖z‖)^2 ≤ ‖f z‖

end Specs.FourVolumeAnalysis.AN04.LowerGrowth

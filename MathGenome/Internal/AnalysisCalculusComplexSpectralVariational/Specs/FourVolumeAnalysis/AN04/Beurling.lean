import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.FourierPlane

namespace FourVolumeAnalysis.AN04.Expected

/-- The two distributional derivatives have the same minus sign on tests. -/
def dbar_beurling : Prop :=
  ∀ h : PlaneL2, ∀ φ, IsPlaneTest Set.univ φ →
    planePairing Set.univ (beurling h) (dbar φ) = planePairing Set.univ h (wirtinger φ)

/-- The global distributional kernel of ∂̄ in area L² is trivial. -/
def eq_zero_of_dbar_eq_zero : Prop :=
  ∀ g : PlaneL2, (∀ φ, IsPlaneTest Set.univ φ →
    planePairing Set.univ g (dbar φ) = 0) → g = 0

end FourVolumeAnalysis.AN04.Expected

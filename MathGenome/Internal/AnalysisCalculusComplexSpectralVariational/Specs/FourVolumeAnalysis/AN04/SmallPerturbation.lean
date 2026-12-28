import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.WeakPlane

namespace FourVolumeAnalysis.AN04.Expected

def smallPerturbationType : Prop :=
  ∀ v : ℂ → ℂ, ContDiff ℝ 1 v → (∀ z, ‖fderiv ℝ v z‖ ≤ 1 / 2) →
    let f := fun z => z + v z
    ContDiff ℝ 1 f ∧
    (∀ z w, (1 / 2 : ℝ) * dist z w ≤ dist (f z) (f w) ∧
      dist (f z) (f w) ≤ (3 / 2 : ℝ) * dist z w) ∧
    IsPlaneHomeomorph Set.univ Set.univ f ∧ PreservesPlaneOrientation Set.univ f

end FourVolumeAnalysis.AN04.Expected

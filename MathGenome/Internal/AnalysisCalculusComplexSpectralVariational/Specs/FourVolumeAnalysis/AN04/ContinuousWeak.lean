import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.WeakPlane

namespace FourVolumeAnalysis.AN04.Expected

def continuousWeak : Prop :=
  ∀ v p q : ℂ → ℂ, Continuous v → Continuous p → Continuous q →
    HasWeakPartialsL2 Set.univ v p q →
    ContDiff ℝ 1 v ∧ ∀ z, HasFDerivAt v (weakDifferential p q z) z

end FourVolumeAnalysis.AN04.Expected

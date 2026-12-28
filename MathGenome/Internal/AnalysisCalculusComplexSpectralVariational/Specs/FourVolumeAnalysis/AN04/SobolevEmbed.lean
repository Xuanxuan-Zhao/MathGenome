import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.FourierPlane

open MeasureTheory
namespace FourVolumeAnalysis.AN04.Expected

def sobolevEmbed : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u : PlaneL2, MemPlaneH2 u →
    ∃ v : ℂ → ℂ, Continuous v ∧ v =ᵐ[volume] u ∧
      ∀ z : ℂ, ‖v z‖ ≤ C * planeH2Norm u

end FourVolumeAnalysis.AN04.Expected

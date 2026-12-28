import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.FourierPlane

open MeasureTheory
open scoped ContDiff

namespace FourVolumeAnalysis.AN04.Expected

def smoothPotential : Prop :=
  ∀ h : ℂ → ℂ, ContDiff ℝ ∞ h → HasCompactSupport h →
    ContDiff ℝ ∞ (cauchyPotential h) ∧
    dbar (cauchyPotential h) = h ∧
    LocallyL2On Set.univ (cauchyPotential h) ∧
    MemLp (wirtinger (cauchyPotential h)) 2 volume

end FourVolumeAnalysis.AN04.Expected

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Wirtinger

open MeasureTheory
open scoped ContDiff

namespace FourVolumeAnalysis.AN04.Expected

def cauchyGreen : Prop :=
  ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ z : ℂ,
    φ z = (1 / (Real.pi : ℂ)) * ∫ w : ℂ, dbar φ w / (z - w) ∂volume

def dbar_cauchyKernel : Prop :=
  EqOnPlaneTests Set.univ (testDerivative dbar (planePairing Set.univ cauchyKernel))
    (fun φ => φ 0)

end FourVolumeAnalysis.AN04.Expected

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.LebesgueCircle

open MeasureTheory Filter ExpandedFA.PartIV.PositiveHarmonic
open scoped Topology
namespace FourVolumeAnalysis.AN04.PoissonSpec

def convergence : Prop :=
  ∀ {g : Circle → ℂ}, Integrable g circleHaar →
    (∀ ζ : Circle, LebesgueCircleSpec.LebesguePoint g ζ →
      ∀ A : ℝ, 1 < A →
        Tendsto (fun z : ℂ => ∫ η, CircleMeasureSpec.P z η • g η ∂circleHaar)
          (𝓝[HardySpec.cone A (CircleMeasureSpec.circleEquiv.symm ζ)] (ζ : ℂ)) (𝓝 (g ζ))) ∧
    (∀ᵐ ζ ∂circleHaar, LebesgueCircleSpec.LebesguePoint g ζ)

end FourVolumeAnalysis.AN04.PoissonSpec

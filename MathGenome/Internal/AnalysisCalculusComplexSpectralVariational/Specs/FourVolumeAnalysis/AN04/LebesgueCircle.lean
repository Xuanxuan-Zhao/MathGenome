import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.CircleMeasure
import Mathlib.MeasureTheory.Covering.DensityTheorem

noncomputable section
open MeasureTheory Filter ExpandedFA.PartIV.PositiveHarmonic
open scoped Topology
namespace FourVolumeAnalysis.AN04.LebesgueCircleSpec

abbrev LebesguePointType := (Circle → ℂ) → Circle → Prop

/-- Use the periodic lift across both ends of any fundamental interval. -/
def LebesguePoint : LebesguePointType := fun g ζ =>
  ∃ θ : ℝ, Circle.exp θ = ζ ∧
    Tendsto (fun r => ⨍ t in Metric.closedBall θ r, ‖g (Circle.exp t) - g ζ‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0)

def ae_lebesguePoint : Prop :=
  ∀ {g : Circle → ℂ}, Integrable g circleHaar →
    ∀ᵐ ζ ∂circleHaar, LebesguePoint g ζ

def chord_isLittleO : Prop :=
  ∀ {g : Circle → ℂ}, Integrable g circleHaar → ∀ {ζ}, LebesguePoint g ζ →
    Asymptotics.IsLittleO (𝓝[>] (0 : ℝ))
      (fun s => ∫ η in {η : Circle | ‖(η : ℂ) - ζ‖ ≤ s}, ‖g η - g ζ‖ ∂circleHaar)
      (fun s => s)

end FourVolumeAnalysis.AN04.LebesgueCircleSpec

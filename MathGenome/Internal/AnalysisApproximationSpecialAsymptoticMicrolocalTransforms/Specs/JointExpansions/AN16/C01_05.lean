import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MellinInterior
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.WeightCoordinates

open MeasureTheory Set Filter Topology
namespace JointExpansions.AN16.Expected

/-- AN16-C01-05, including admissible boundary lines. -/
def mellinStrip : Prop :=
  mellinInterior ∧
  (∀ (f : ℝ → ℂ) (c : ℝ), c ∈ mellinExponents f →
    let m := fun u : ℝ => Real.exp (c*u) • f (Real.exp u)
    Integrable m ∧ eLpNorm m 1 volume = mellinNorm c 1 f ∧
    (∀ τ : ℝ, mellinTransform f (c + Complex.I*τ) = fourier m (-τ) ∧
      ‖mellinTransform f (c + Complex.I*τ)‖ ≤ (mellinNorm c 1 f).toReal) ∧
    Tendsto (fun τ : ℝ => mellinTransform f (c + Complex.I*τ)) (cocompact ℝ) (𝓝 0)) ∧
  ∀ (f : ℝ → ℂ) (α β C : ℝ), α < β →
    (∀ᶠ x in 𝓝[>] (0 : ℝ), ‖f x‖ ≤ C * x ^ (-α)) →
    (∀ᶠ x in atTop, ‖f x‖ ≤ C * x ^ (-β)) →
    (∀ a b : ℝ, 0 < a → a ≤ b → IntegrableOn f (Icc a b)) →
    Ioo α β ⊆ mellinExponents f

end JointExpansions.AN16.Expected

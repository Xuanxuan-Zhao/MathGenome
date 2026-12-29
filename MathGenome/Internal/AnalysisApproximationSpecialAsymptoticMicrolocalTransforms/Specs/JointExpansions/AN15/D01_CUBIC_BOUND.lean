import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.CubicData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.FirstDerivative

open Set MeasureTheory
namespace Specs.JointExpansions.AN15

/-- The endpoints may independently be present or absent. -/
def cubicBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ {A B : ℝ} {J : Set ℝ} {b : ℝ → ℂ} (ζ L s : ℝ),
    Ioo A B ⊆ J → J ⊆ Icc A B →
    ContDiffOn ℝ 1 b J → BddAbove ((fun x => ‖b x‖) '' J) →
    IntegrableOn (derivWithin b J) J → 1 ≤ L → (s = 1 ∨ s = -1) →
    ‖∫ x in J, Complex.exp (Complex.I * L * ↑(s * realCubicPhase ζ x)) * b x‖ ≤
      C * L ^ (-1 / 3 : ℝ) * (sSup ((fun x => ‖b x‖) '' J) +
        ∫ x in J, ‖derivWithin b J x‖)

end Specs.JointExpansions.AN15

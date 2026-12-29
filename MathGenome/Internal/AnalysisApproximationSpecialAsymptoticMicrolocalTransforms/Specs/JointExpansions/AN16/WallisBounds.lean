import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.LegendreEquation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real Specs.JointExpansions.AN13
namespace Specs.JointExpansions.AN16

def wallisBoundsType : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    let b := (4 ^ j : ℝ)⁻¹ * ((2*j).choose j : ℝ)
    2 / (π * (2 * j + 1)) ≤ b ^ 2 ∧ b ^ 2 ≤ 1 / (π * j)

def evenMultiplierBoundsType : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ j : ℕ,
    let l : ℝ := 2 * j
    let w := Real.sqrt (1 + l * (l + 1)) * |(legendre (2*j)).eval 0| ^ 2
    c ≤ w ∧ w ≤ C

end Specs.JointExpansions.AN16

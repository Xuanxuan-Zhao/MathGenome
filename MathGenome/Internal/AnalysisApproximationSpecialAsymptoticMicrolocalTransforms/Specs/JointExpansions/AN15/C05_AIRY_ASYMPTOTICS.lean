import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AirySector
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C05_AIRY

open Complex
open scoped Real
namespace JointExpansions.AN15.Airy.Expected

def connection : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ r : ℝ, R ≤ r →
    let ξ : ℂ := 2 * (r : ℂ) ^ (3/2 : ℂ) / 3
    let θ : ℂ := ξ + π / 4
    let b := C * r ^ (-(3/2) : ℝ)
    ‖(Real.sqrt π : ℂ) * (r : ℂ) ^ (1/4 : ℂ) * Ai (-r) - sin θ‖ ≤ b ∧
    ‖(Real.sqrt π : ℂ) * (r : ℂ) ^ (-(1/4) : ℂ) * deriv Ai (-r) + cos θ‖ ≤ b ∧
    ‖(Real.sqrt π : ℂ) * (r : ℂ) ^ (1/4 : ℂ) * Bi (-r) - cos θ‖ ≤ b ∧
    ‖(Real.sqrt π : ℂ) * (r : ℂ) ^ (-(1/4) : ℂ) * deriv Bi (-r) - sin θ‖ ≤ b ∧
    ∃ e d : ℂ, ‖e‖ ≤ b ∧ ‖d‖ ≤ b ∧
      Bi r = (r : ℂ) ^ (-(1/4) : ℂ) / Real.sqrt π * exp ξ * (1 + e) ∧
      deriv Bi r = (r : ℂ) ^ (1/4 : ℂ) / Real.sqrt π * exp ξ * (1 + d)

def asymptotics : Prop :=
  Ai_sector ∧ connection ∧
    ∀ z : ℂ, Ai z * deriv Bi z - deriv Ai z * Bi z = 1 / π

end JointExpansions.AN15.Airy.Expected

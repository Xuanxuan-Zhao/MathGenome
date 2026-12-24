import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Radius
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

namespace YeChenII.RingMetricSpec

open CoverdefsSpec

def annulusHyperbolicDensity_type : Prop :=
  ∀ {a b : ℝ} {z : ℂ}, 0 < a → a < ‖z‖ → ‖z‖ < b →
    planeHyperbolicDensity {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} z =
      Real.pi / (‖z‖ * Real.log (b / a) *
        Real.sin (Real.pi * Real.log (‖z‖ / a) / Real.log (b / a)))

def annulusMiddleHyperbolicDensity_type : Prop :=
  ∀ {a b : ℝ} {z : ℂ}, 0 < a → a < b → ‖z‖ = Real.sqrt (a * b) →
    planeHyperbolicDensity {w : ℂ | a < ‖w‖ ∧ ‖w‖ < b} z =
      Real.pi / (‖z‖ * Real.log (b / a))

def puncturedDiskCoveringRadius_type : Prop :=
  ∀ {c z : ℂ} {b : ℝ}, 0 < ‖z - c‖ → ‖z - c‖ < b →
    planeCoveringRadius {w : ℂ | 0 < ‖w - c‖ ∧ ‖w - c‖ < b} z =
      2 * ‖z - c‖ * Real.log (b / ‖z - c‖)

end YeChenII.RingMetricSpec

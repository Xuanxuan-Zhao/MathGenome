import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D01_CUBIC_BOUND

noncomputable section
namespace Specs.JointExpansions.AN15

/-- Cartesian coordinates of exp(±iπ/3) for s = ±1. -/
def rayDir (s : ℝ) : ℂ := ↑(1/2 : ℝ) + ↑(s * Real.sqrt 3 / 2) * Complex.I

def rayIntegral (ρ : ℝ) (f : ℂ → ℂ) : ℂ :=
  (∫ v in (0:ℝ)..ρ, f (v * rayDir 1) * rayDir 1) -
  (∫ v in (0:ℝ)..ρ, f (v * rayDir (-1)) * rayDir (-1))

def rayWeight (L z : ℝ) := Real.exp (L * (-2 * Real.sqrt (max z 0) ^ 3 / 3))

def rayEstimate : Prop :=
  ∀ (a : ℂ × ℂ → ℂ) (R η ρ δ : ℝ),
    AnalyticOnNhd ℂ a (Metric.ball 0 R ×ˢ Metric.ball 0 η) →
    0 < ρ → ρ < R → 0 < δ → δ < min η (ρ^2/100) →
    ∃ C : ℝ, 0 < C ∧ ∀ L z : ℝ, 1 ≤ L → |z| ≤ δ →
      ‖rayIntegral ρ (fun t => Complex.exp (L * cubicPhase z t) * a (t,z))‖ ≤
        C * rayWeight L z * L ^ (-1/3 : ℝ)

end Specs.JointExpansions.AN15

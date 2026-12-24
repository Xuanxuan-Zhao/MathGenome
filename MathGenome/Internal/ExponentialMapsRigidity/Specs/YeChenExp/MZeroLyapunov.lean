import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

open Filter
open scoped Topology

namespace Specs.YeChenExp.MZeroLyapunov

/-- Under the standing hypotheses of Section 14, the ordinary Euclidean
Lyapunov exponent at zero exists and is zero. -/
def singular_orbit_zero_lyapunov_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ),
    MRegime.MRegime c μ → CPuzzleDef.PuzzleBoundary c Γ →
    Tendsto (fun n : ℕ => Real.log ‖Exp.D c n‖ / (n : ℝ)) atTop (𝓝 0)

end Specs.YeChenExp.MZeroLyapunov

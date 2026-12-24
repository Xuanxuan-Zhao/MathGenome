import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MMatchData

open Filter
open scoped Topology

namespace Specs.YeChenExp.M172

/-- Proposition 17.2: a positive return on the prescribed history, with identity
convergence on a fixed neighborhood of the rescaled terminal point. -/
def matching_at_prescribed_endpoint_type : Prop :=
  ∀ c μ Γ U r m H w, MMatchData.MatchingHypotheses c μ Γ U r m H w →
    ∃ (D : ℕ → ℕ) (s : ℝ), 0 < s ∧
      (∀ᶠ n in Limits.freeFilter U, 1 ≤ D n ∧ D n ≤ H.q n) ∧
      Tendsto (fun n => CPuzzleDef.lagPoint c (H.x n) (H.q n) (D n) / (r n : ℂ))
        (Limits.freeFilter U) (𝓝 w) ∧
      TendstoLocallyUniformlyOn (Scales.rescaledIterate c r D) id
        (Limits.freeFilter U) (Metric.ball w s)

end Specs.YeChenExp.M172

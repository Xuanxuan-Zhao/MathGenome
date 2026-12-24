import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadialDecay

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.MLateDerivatives

open Base MCap MImages MRescale

/-- The rational cutoffs are eventually below the history length. As the cutoff
threshold decreases to zero, their limiting hyperbolic derivatives converge
locally uniformly to one on the source disk. -/
def source_cap_late_derivatives_type : Prop :=
  ∀ c μ Γ U r m H G₀, HasForbiddenCap c μ Γ U r m H G₀ →
    (∀ δ : ℚ, 0 < δ →
      ∀ᶠ n in Limits.freeFilter U, cutoffTime c r (δ : ℝ) n < H.q n) ∧
    TendstoLocallyUniformlyOn
      (fun δ : ℚ => sourceHyperbolicDerivLimit c U H (cutoffTime c r (δ : ℝ)))
      (fun _ => (1 : ℝ)) (𝓝[>] (0 : ℚ)) unitDisk

end Specs.YeChenExp.MLateDerivatives

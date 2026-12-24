import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCap

open Filter

namespace Specs.YeChenExp.MConstantLocation

open MCap MImages MSingularSet

/-- A finite constant source-image limit at an effective, positive lag in the
common cap setting belongs to the closed singular set at the same scales. -/
def source_cap_constant_location_type : Prop :=
  ∀ c μ Γ U r m H G₀, HasForbiddenCap c μ Γ U r m H G₀ →
    ∀ (i : ℕ → ℕ) (p : ℂ), i ∈ Scales.effectiveTimes c U r →
      (∀ᶠ n in Limits.freeFilter U, 1 ≤ i n ∧ i n < H.q n) →
      IsSourceImageLimit c U r H i (fun _ => D12Complex.sphereFinite p) →
      p ∈ closedSingularSet c U r

end Specs.YeChenExp.MConstantLocation

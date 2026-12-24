import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImages

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.MImageLimits

open MImages

/-- The limits and the compact lower bound for the source images in §16.2,
before imposing the additional hypotheses on the terminal limit. -/
def source_image_limits_type : Prop :=
  ∀ c μ Γ U r m H, IsSourceDiskHistory c μ Γ U r m H →
    (∃ G₀ : ℂ → ℂ,
      TendstoLocallyUniformlyOn (fun n => sourceImage c r H n 0) G₀
        (Limits.freeFilter U) Base.unitDisk ∧
      D12Complex.HolomorphicOn Base.unitDisk G₀ ∧
      (∀ z ∈ Base.unitDisk, G₀ z ≠ 0 ∧ deriv G₀ z ≠ 0)) ∧
    (∀ i : ℕ → ℕ, (∀ᶠ n in Limits.freeFilter U, i n < H.q n) →
      ∃ G : ℂ → Base.Sphere, IsSourceImageLimit c U r H i G ∧
        (EqOn G (fun _ => D12Complex.sphereInfty) Base.unitDisk ∨
          (∃ a : ℂ, a ≠ 0 ∧ EqOn G (fun _ => D12Complex.sphereFinite a) Base.unitDisk) ∨
          ∃ g : ℂ → ℂ, EqOn G (D12Complex.sphereFinite ∘ g) Base.unitDisk ∧
            D12Complex.HolomorphicOn Base.unitDisk g ∧
            ∀ z ∈ Base.unitDisk, g z ≠ 0 ∧ deriv g z ≠ 0)) ∧
    (∀ K : Set ℂ, IsCompact K → K ⊆ Base.unitDisk →
      ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in Limits.freeFilter U,
        ∀ i < H.q n, ∀ z ∈ K, a ≤ ‖sourceImage c r H n i z‖)

end Specs.YeChenExp.MImageLimits

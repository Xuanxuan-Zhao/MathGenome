import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusChoice

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.MRadialDecay

open Base MCap MCapEnergy MImages MRadiusChoice MSingularSet

/-- On a single radius of the cap, every effective positive lag through the
source length has a disk-valued transition limit that factors through the
terminal image near the tail. Its hyperbolic derivative vanishes at the radial
endpoint and is strictly less than one at the disk center. -/
def source_cap_radial_decay_type : Prop :=
  ∀ c μ Γ U r m H G₀, HasForbiddenCap c μ Γ U r m H G₀ →
    ∀ ξ₀ ∈ T, ∀ s : ℝ, 0 < s → s < 1 →
      let E := unitDisk ∩ disk ξ₀ s
      (∀ i G, IsNonconstantEffectiveSourceImageLimit c U r H i G → UnivalentOn E G) →
      (∀ i j G J, IsNonconstantEffectiveSourceImageLimit c U r H i G →
        IsNonconstantEffectiveSourceImageLimit c U r H j J →
        ¬ (i =ᶠ[Limits.freeFilter U] j) → Disjoint (G '' E) (J '' E)) →
      ∃ I ρ₀, I ⊆ T ∩ disk ξ₀ s ∧ IsRadialSector E I ρ₀ ∧
        ∃ ξ ∈ I, HasCommonRadialBound c U r H ρ₀ ξ ∧
          ∃ w ∉ singularCandidateSet c U r,
            Tendsto (fun ρ : ℝ => G₀ ((ρ : ℂ) * ξ)) (𝓝[<] 1) (𝓝 w) ∧
            Tendsto (fun ρ : ℝ => (1 - ρ) * ‖deriv G₀ ((ρ : ℂ) * ξ)‖)
              (𝓝[<] 1) (𝓝 0) ∧
            (∀ t ∈ Scales.effectiveTimes c U r,
              (∀ᶠ n in Limits.freeFilter U, 1 ≤ t n ∧ t n ≤ H.q n) →
              ∃ Ψ : ℂ → ℂ, D12Complex.HolomorphicOn unitDisk Ψ ∧
                MapsTo Ψ unitDisk unitDisk ∧ Ψ 0 = 0 ∧
                TendstoLocallyUniformlyOn (fun n => sourceTransition c H n (t n))
                  Ψ (Limits.freeFilter U) unitDisk ∧
                (∃ R > 0, ∃ P : ℂ → ℂ, D12Complex.HolomorphicOn (disk w R) P ∧
                  MapsTo P (disk w R) unitDisk ∧
                  ∀ᶠ (ρ : ℝ) in 𝓝[<] 1, G₀ ((ρ : ℂ) * ξ) ∈ disk w R ∧
                    Ψ =ᶠ[𝓝 ((ρ : ℂ) * ξ)] P ∘ G₀) ∧
                (∀ z ∈ unitDisk, sourceHyperbolicDerivLimit c U H t z =
                  (1 - ‖z‖ ^ 2) * ‖deriv Ψ z‖ / (1 - ‖Ψ z‖ ^ 2)) ∧
                Tendsto (fun ρ : ℝ => sourceHyperbolicDerivLimit c U H t ((ρ : ℂ) * ξ))
                  (𝓝[<] 1) (𝓝 0) ∧
                sourceHyperbolicDerivLimit c U H t 0 < 1) ∧
            H.q ∉ Scales.effectiveTimes c U r

end Specs.YeChenExp.MRadialDecay

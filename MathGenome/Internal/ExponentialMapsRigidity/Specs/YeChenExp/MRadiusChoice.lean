import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCapEnergy

open Filter MeasureTheory Set
open scoped Topology

namespace Specs.YeChenExp.MRadiusChoice

open Base MCap MCapEnergy MImages MSingularSet

/-- One positive lower bound on the whole tail for the finite effective limits,
including the constant ones. Infinite limits impose no modulus constraint. -/
def HasCommonRadialBound (c : ℂ) (U : Limits.FreeUltrafilter) (r : ℕ → ℝ)
    (H : SourceDiskData) (ρ₀ : ℝ) (ξ : ℂ) : Prop :=
  ∃ b > 0, ∀ (i : ℕ → ℕ) (G : ℂ → ℂ),
    i ∈ Scales.effectiveTimes c U r →
    (∀ᶠ n in Limits.freeFilter U, i n < H.q n) →
    IsSourceImageLimit c U r H i (D12Complex.sphereFinite ∘ G) →
    ∀ ρ ∈ Ico ρ₀ 1, b ≤ ‖G ((ρ : ℂ) * ξ)‖

/-- The radius in Appendix F.1, along with the full-measure common lower bound
on the chosen arc. -/
def source_cap_radius_choice_type : Prop :=
  ∀ c μ Γ U r m H G₀, HasForbiddenCap c μ Γ U r m H G₀ →
    ∀ ξ₀ ∈ T, ∀ s : ℝ, 0 < s → s < 1 →
    let E := unitDisk ∩ disk ξ₀ s
    (∀ i G, IsNonconstantEffectiveSourceImageLimit c U r H i G → UnivalentOn E G) →
    (∀ i j G J, IsNonconstantEffectiveSourceImageLimit c U r H i G →
      IsNonconstantEffectiveSourceImageLimit c U r H j J →
      ¬ (i =ᶠ[Limits.freeFilter U] j) → Disjoint (G '' E) (J '' E)) →
    ∃ I ρ₀, I ⊆ T ∩ disk ξ₀ s ∧ IsRadialSector E I ρ₀ ∧
      (∀ᵐ θ ∂(volume.restrict (arcAngles I)),
        HasCommonRadialBound c U r H ρ₀ (direction θ)) ∧
      ∃ ξ ∈ I, HasCommonRadialBound c U r H ρ₀ ξ ∧
        ∃ w ∉ singularCandidateSet c U r,
          Tendsto (fun ρ : ℝ => G₀ ((ρ : ℂ) * ξ)) (𝓝[<] 1) (𝓝 w) ∧
          Tendsto (fun ρ : ℝ => (1 - ρ) * ‖deriv G₀ ((ρ : ℂ) * ξ)‖)
            (𝓝[<] 1) (𝓝 0)

end Specs.YeChenExp.MRadiusChoice

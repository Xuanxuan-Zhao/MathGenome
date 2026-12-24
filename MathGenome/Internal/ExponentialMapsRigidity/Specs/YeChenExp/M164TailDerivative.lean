import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusChoice

open Filter Set

namespace Specs.YeChenExp.M164TailDerivative

open Base MCap MCapEnergy MImages MRadiusChoice MRescale

/-- A single effective rational cutoff has limiting hyperbolic derivative at
least one half along a shortened tail of the supplied ray in the cap. -/
def source_cap_tail_derivative_type : Prop :=
  ∀ c μ Γ U r m H G₀, HasForbiddenCap c μ Γ U r m H G₀ →
    ∀ ξ₀ ∈ T, ∀ s : ℝ, 0 < s → s < 1 →
      let E := unitDisk ∩ disk ξ₀ s
      UnivalentOn E G₀ →
      (∀ i G, IsNonconstantEffectiveSourceImageLimit c U r H i G → UnivalentOn E G) →
      (∀ i j G J, IsNonconstantEffectiveSourceImageLimit c U r H i G →
        IsNonconstantEffectiveSourceImageLimit c U r H j J →
        ¬ (i =ᶠ[Limits.freeFilter U] j) → Disjoint (G '' E) (J '' E)) →
      ∀ I ρ₀, I ⊆ T ∩ disk ξ₀ s → IsRadialSector E I ρ₀ →
        ∀ ξ ∈ I, HasCommonRadialBound c U r H ρ₀ ξ →
          H.q ∉ Scales.effectiveTimes c U r →
          ∃ δ : ℚ, 0 < δ ∧ ∃ ρ₁ ∈ Ico ρ₀ 1,
            let a := cutoffTime c r (δ : ℝ)
            a ∈ Scales.effectiveTimes c U r ∧
            (∀ᶠ n in Limits.freeFilter U, 1 ≤ a n ∧ a n ≤ H.q n) ∧
            ∀ ρ ∈ Ico ρ₁ 1, 1 / 2 ≤ sourceHyperbolicDerivLimit c U H a ((ρ : ℂ) * ξ)

end Specs.YeChenExp.M164TailDerivative

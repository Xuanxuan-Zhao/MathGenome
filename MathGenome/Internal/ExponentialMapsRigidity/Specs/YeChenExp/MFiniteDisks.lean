import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusChoice
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Hyperbolic

open Filter Set
open scoped ENNReal

namespace Specs.YeChenExp.MFiniteDisks

open Base Geometry MCap MImages MRadiusChoice

/-- On a shortened common radial tail, the lower bound for finite image limits
passes to every finite collection of lags up through an effective lag. The
images of the small hyperbolic ball are pairwise disjoint, and those with
hyperbolic derivative at least one half contain disks of comparable radius. -/
def source_cap_finite_disks_type : Prop :=
  ∃ κ : ℝ → ℝ, (∀ d > 0, 0 < κ d) ∧
  ∀ c μ Γ U r m H G₀, HasForbiddenCap c μ Γ U r m H G₀ →
    ∀ ξ₀ ∈ T, ∀ s : ℝ, 0 < s → s < 1 →
      let E := unitDisk ∩ disk ξ₀ s
      UnivalentOn E G₀ →
      (∀ i G, IsNonconstantEffectiveSourceImageLimit c U r H i G → UnivalentOn E G) →
      (∀ i j G J, IsNonconstantEffectiveSourceImageLimit c U r H i G →
        IsNonconstantEffectiveSourceImageLimit c U r H j J →
        ¬ (i =ᶠ[Limits.freeFilter U] j) → Disjoint (G '' E) (J '' E)) →
      ∀ ξ ∈ T ∩ disk ξ₀ s, ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ < 1 →
        HasCommonRadialBound c U r H ρ₀ ξ →
        H.q ∉ Scales.effectiveTimes c U r →
        ∃ ρ₁ ∈ Ico ρ₀ 1, ∃ cStar > 0, ∃ d > 0,
          HasCommonRadialBound c U r H ρ₁ ξ ∧
          ∀ ρ ∈ Ico ρ₁ 1,
            let z := (ρ : ℂ) * ξ
            let B := hyperbolicBall unitDisk z (ENNReal.ofReal d)
            hyperbolicBall unitDisk z (ENNReal.ofReal (2 * d)) ⊆ E ∧
            (∀ (i : ℕ → ℕ) (G : ℂ → ℂ),
              i ∈ Scales.effectiveTimes c U r →
              (∀ᶠ n in Limits.freeFilter U, i n < H.q n) →
              IsSourceImageLimit c U r H i (D12Complex.sphereFinite ∘ G) →
              2 * cStar ≤ ‖G z‖) ∧
            (∀ ℓ ∈ Scales.effectiveTimes c U r,
              ∀ᶠ n in Limits.freeFilter U,
                (∀ i ≤ ℓ n, cStar ≤ ‖sourceImage c r H n i z‖) ∧
                (∀ i ≤ ℓ n, ∀ j ≤ ℓ n, i < j →
                  Disjoint (sourceImage c r H n i '' B) (sourceImage c r H n j '' B)) ∧
                ∀ i ≤ ℓ n, 1 ≤ i → 1 / 2 ≤ sourceHyperbolicDeriv c H n i z →
                  let F := (Exp.f c)^[H.q n - i] ∘ H.chart n (H.q n)
                  let V := CPuzzleDef.lagPiece c Γ (H.x n) (H.q n) m i
                  disk (F z) (κ d * conformalRadius V (F z)) ⊆ F '' B)

end Specs.YeChenExp.MFiniteDisks

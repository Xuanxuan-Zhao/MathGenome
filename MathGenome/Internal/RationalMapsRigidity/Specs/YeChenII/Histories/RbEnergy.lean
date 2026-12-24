import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiEnergyData

namespace YeChenII.RbEnergySpec

open DiskSpec (S)
open CoverdefsSpec (IsUniformlyThick)
open HiEnergySpec (MarkedEnergyData)

/-- Lemma 13.4. The upper radius threshold is chosen from the uniform
geometry alone. The estimate applies to every positive inner radius factor
for which the balls are relatively compact in their marked components. -/
def rbEnergy_type : Prop :=
  ∀ (𝒰 : Set (Set S)), IsUniformlyThick 𝒰 →
    ∃ β : ℝ, 0 < β ∧
      ∀ (b α : ℝ), 0 < b → 0 < α →
        ∃ C : ℝ, 0 < C ∧
          ∀ (d : MarkedEnergyData) (b₀ : ℝ) (q : ℤ) (c : S) (γ : ℝ),
            d.HasMarkedDomains → d.HasThickDomains 𝒰 →
            d.HasRadiusComparison b b₀ → b₀ ≤ β →
            d.HasCompactInnerBalls α → d.HasCutoff q →
            c ∈ d.U → 0 < γ → γ ≤ 1 → d.HasAmbientGreenBound c γ →
            d.energySum c ≤ C * γ * (1 + (d.P α q : ℝ))

end YeChenII.RbEnergySpec

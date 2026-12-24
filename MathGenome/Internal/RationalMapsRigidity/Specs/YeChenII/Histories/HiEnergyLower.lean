import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.RbPair

namespace YeChenII.HiEnergyLowerSpec

open DiskSpec (S)
open CoverdefsSpec (IsUniformlyThick coveringRadius)
open GreenSpec (sphereGreen sphereGreenExtended)
open HiGreenSpec (greenDifference truncatedGreen)
open EnergySpec (dirichletPairing)

/-- The uniform lower bound for the truncated pairing in the intersection-energy
estimate. The Green bound uses the extended kernel, which is infinite at the pole. -/
def lowerGreenPairing_type : Prop :=
  ∀ {𝒰 : Set (Set S)}, IsUniformlyThick 𝒰 →
    ∃ b₀ : ℝ, 0 < b₀ ∧
      ∀ {U D Y : Set S}, U ∈ 𝒰 → D ∈ 𝒰 → Y ∈ 𝒰 →
        Y ⊆ D → D ⊆ U → ∀ {z c : S}, z ∈ Y → c ∈ U →
        ∀ {γ : ℝ}, 0 < γ → γ ≤ 1 →
          sphereGreenExtended U c z ≤ ENNReal.ofReal γ →
          coveringRadius Y z ≤ b₀ * coveringRadius D z →
          sphereGreen D z c / 2 ≤
            dirichletPairing (greenDifference D Y z) (truncatedGreen U c (4 * γ))

end YeChenII.HiEnergyLowerSpec

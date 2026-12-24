import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiEnergyData

open Set

namespace YeChenII.HiEnergyContactsSpec

open DiskSpec (S)
open HiEnergySpec (MarkedEnergyData)
open EnergySpec (dirichletPairing HasFiniteDirichletEnergy)
open HiGreenSpec (dirichletEnergy)

/-- Pairings at times for which the second domain lies in the first open set. -/
def markedGreenDifference_pair_nonpos_type : Prop :=
  ∀ (d : MarkedEnergyData) (𝒰 : Set (Set S)),
    d.HasMarkedDomains → d.HasThickDomains 𝒰 →
    ∀ i ∈ d.indices, ∀ j ∈ d.indices, d.D j ⊆ d.V i →
      dirichletPairing (d.p i) (d.p j) ≤ 0

/-- Uniform energy bounds for both inner-ball subtractions and the two
boundary contacts forced by a positive pairing in either family. -/
def markedInnerBall_energy_contacts_type : Prop :=
  ∀ (𝒰 : Set (Set S)), CoverdefsSpec.IsUniformlyThick 𝒰 →
    ∀ (b α : ℝ), 0 < b → 0 < α →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : MarkedEnergyData) (b₀ : ℝ),
        d.HasMarkedDomains → d.HasThickDomains 𝒰 →
        d.HasRadiusComparison b b₀ → d.HasCompactInnerBalls α →
        (∀ i ∈ d.indices,
          HasFiniteDirichletEnergy (d.hD α i) ∧
          HasFiniteDirichletEnergy (d.hY α i) ∧
          dirichletEnergy (d.hD α i) ≤ C ∧ dirichletEnergy (d.hY α i) ≤ C) ∧
        (∀ i ∈ d.indices, ∀ j ∈ d.indices,
          (0 < dirichletPairing (d.hD α i) (d.hD α j) ∨
            0 < dirichletPairing (d.hY α i) (d.hY α j)) → d.HasContact α i j)

end YeChenII.HiEnergyContactsSpec

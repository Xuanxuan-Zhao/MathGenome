import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChainDef

open Set Filter MeasureTheory
open scoped Topology

namespace Specs.YeChenExp.CChainVelocity

open Base (unitDisk)
open CChainDef

/-- One set of good interior times works for all spatial points. The limits
are locally uniform in the disk, with a two-sided limit for the time
derivative and a right-hand limit for the transition. -/
def chainVelocity_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioo 0 (chainEndTime Ω) ∧
      (∀ᵐ K ∂chainTimeMeasure (chainEndTime Ω), K ∈ E) ∧
      ∀ K ∈ E, ∃ V p : ℂ → ℂ,
        D12Complex.HolomorphicOn unitDisk V ∧
        D12Complex.HolomorphicOn unitDisk p ∧ p 0 = 1 ∧
        (∀ z ∈ unitDisk, 0 ≤ (p z).re ∧
          V z = -(z * deriv (chainInitialTransition U K) z * p z)) ∧
        TendstoLocallyUniformlyOn
          (fun t : ℝ => fun z =>
            (chainInitialTransition U t z - chainInitialTransition U K z) / (↑(t - K) : ℂ))
          V (𝓝[≠] K) unitDisk ∧
        TendstoLocallyUniformlyOn
          (fun h : ℝ => fun z => (chainTransition U K (K + h) z - z) / (h : ℂ))
          (fun z => -(z * p z)) (𝓝[>] 0) unitDisk

end Specs.YeChenExp.CChainVelocity

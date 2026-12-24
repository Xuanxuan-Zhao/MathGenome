import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncCompare
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPoissonMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Basic

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

namespace Specs.YeChenExp.CTruncDrive

open Base (T unitDisk)
open Geometry (green)
open CChainDef CTruncDef CTruncCompare

/-- Weak convergence on the closed disk, expressed using bounded continuous
tests on the ambient plane. The step measures and the limit are carried by
the closed disk, where every continuous real test has such an extension. -/
def chainTruncationStepMeasure_tendsto_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ} {ν : ChainDrivingKernel},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    HasChainVariation U (chainEndTime Ω) ν →
    ∀ K ∈ Ioo 0 (chainEndTime Ω),
      (∀ A B : ℝ, 0 ≤ A → A < B → B ≤ chainEndTime Ω → K ∈ Ioo A B →
        ∀ y ∈ U B, y ≠ 0 →
          HasDerivAt (fun t => (green (U t) 0 y).toReal)
            (-(∫ ξ : T, chainPoissonKernel (chainChart U K y) ξ.val ∂ν K)) K) →
      ∀ f : ℂ →ᵇ ℝ,
        Tendsto (fun h => ∫ z, f z ∂chainTruncationStepMeasure U K h)
          (𝓝[>] 0) (𝓝 (∫ ξ : T, f ξ.val ∂ν K))

/-- The driving average of the directional loss is bounded by the rate
of decrease of the truncation loss at almost every time. -/
def chainDirectionalLoss_deriv_bound_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ} {ν : ChainDrivingKernel},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    HasChainVariation U (chainEndTime Ω) ν →
    ∀ r > 0, ∀ᵐ K ∂chainTimeMeasure (chainEndTime Ω),
      DifferentiableAt ℝ (chainTruncationLoss U r) K ∧
      (∫ ξ : T, chainDirectionalLoss U r K ξ ∂ν K) ≤
        -deriv (chainTruncationLoss U r) K

/-- The integrated loss and the mass of directions with loss above one half. -/
def chainDirectionalLoss_driving_bounds_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ} {ν : ChainDrivingKernel},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    HasChainVariation U (chainEndTime Ω) ν →
    ∀ r > 0,
      let ω := chainDrivingMeasure (chainEndTime Ω) ν
      let A := fun p : ℝ × T => chainDirectionalLoss U r p.1 p.2
      (∫ p, A p ∂ω) ≤ chainTruncationLoss U r 0 ∧
        ω {p | 1 / 2 < A p} ≤ ENNReal.ofReal (2 * chainTruncationLoss U r 0)

end Specs.YeChenExp.CTruncDrive

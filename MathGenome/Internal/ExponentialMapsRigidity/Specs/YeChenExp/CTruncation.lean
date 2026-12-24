import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncDrive
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CDirectional
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncatedBall

open Set MeasureTheory
open Classical
open scoped BigOperators ENNReal

namespace Specs.YeChenExp.CTruncation

open Base (T planeArea unitDisk)
open Geometry (hyperbolicBall)
open CChainDef CTruncDef

/-- The marked-point estimate from (3.9), with the individual ball bounds.
The multiplicity counts indices, so a repeated mark contributes at each occurrence. -/
def chainTruncation_marked_bound_type : Prop :=
  ∀ M : ℝ, 0 < M →
    ∃ ρ₀ c C : ℝ, 0 < ρ₀ ∧ 0 < c ∧ 0 < C ∧
      ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
        IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
        ∀ r > 0, ∀ K ∈ Icc 0 (chainEndTime Ω), ∀ ξ : T,
          chainDirectionalLoss U r K ξ ≤ 1 / 2 →
          ∀ (m : ℕ) (x : Fin m → ℂ),
            (∀ i, x i ∈ U K ∧ r ≤ ‖x i‖ ∧ centeredGreen (U K) (x i) ≤ ENNReal.ofReal M) →
            ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ₀ → ∀ N : ℝ,
              let H := fun i => hyperbolicBall (U K) (x i) (ENNReal.ofReal ρ)
              let B := fun i => chainChart U K '' H i
              let gP := fun i => (centeredGreen (U K) (x i)).toReal *
                chainPoissonKernel (chainChart U K (x i)) ξ.val
              (∀ y : ℂ, ((Finset.univ.filter fun i => y ∈ H i).card : ℝ) ≤ N) →
                (∀ i, Disjoint (H i) (chainTruncatedComponent U r K) ∧
                  B i ⊆ unitDisk \ chainTruncatedDisk U r K ∧
                  ENNReal.ofReal (c * ρ ^ 2 * gP i) ≤
                    ∫⁻ u in B i, ENNReal.ofReal ((‖u - ξ.val‖ ^ 2)⁻¹) ∂planeArea) ∧
                ∑ i, gP i ≤ C * N * (ρ ^ 2)⁻¹ * chainDirectionalLoss U r K ξ

/-- Lemma 8.3, for the interpolation and driving kernel of Lemma 8.2. -/
def chainDirectionalTruncation_type : Prop :=
  chainTruncation_marked_bound_type ∧
  ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ} {ν : ChainDrivingKernel},
      IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
      HasChainVariation U (chainEndTime Ω) ν →
      ∀ r > 0,
        (∀ K ∈ Icc 0 (chainEndTime Ω),
          IsChainDomain (chainTruncatedComponent U r K) ∧
          0 ≤ chainTruncationLoss U r K ∧
          ∀ ξ : T, chainDirectionalLoss U r K ξ ∈ Icc 0 1) ∧
        AntitoneOn (chainTruncationLoss U r) (Icc 0 (chainEndTime Ω)) ∧
        LipschitzOnWith 1 (chainTruncationLoss U r) (Icc 0 (chainEndTime Ω)) ∧
        chainTruncationLoss U r 0 ≤ C * (chainInitialRadius Ω / r) ∧
        Measurable (fun p : Icc 0 (chainEndTime Ω) × T =>
          chainDirectionalLoss U r p.1 p.2) ∧
        (∀ᵐ K ∂chainTimeMeasure (chainEndTime Ω),
          DifferentiableAt ℝ (chainTruncationLoss U r) K ∧
          (∫ ξ : T, chainDirectionalLoss U r K ξ ∂ν K) ≤
            -deriv (chainTruncationLoss U r) K) ∧
        (∀ K ∈ Icc 0 (chainEndTime Ω), ∀ ξ : T,
          let α := chainDirectionalLoss U r K ξ
          α ≤ 1 / 2 →
            IntegrableOn (fun u : ℂ => (‖u - ξ.val‖ ^ 2)⁻¹)
              (unitDisk \ chainTruncatedDisk U r K) planeArea ∧
            (∫ u in unitDisk \ chainTruncatedDisk U r K,
              (‖u - ξ.val‖ ^ 2)⁻¹ ∂planeArea) ≤ Real.pi * Real.log (1 / (1 - α)) ∧
            Real.pi * Real.log (1 / (1 - α)) ≤ (2 * Real.pi * Real.log 2) * α) ∧
        (let ω := chainDrivingMeasure (chainEndTime Ω) ν
         let A := fun p : ℝ × T => chainDirectionalLoss U r p.1 p.2
         (∫ p, A p ∂ω) ≤ chainTruncationLoss U r 0 ∧
           ω {p | 1 / 2 < A p} ≤ ENNReal.ofReal (2 * chainTruncationLoss U r 0))

end Specs.YeChenExp.CTruncation

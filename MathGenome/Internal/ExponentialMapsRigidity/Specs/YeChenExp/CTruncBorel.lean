import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTruncDef
import Mathlib.Topology.Semicontinuity.Basic

open Set
open scoped ENNReal Topology

namespace Specs.YeChenExp.CTruncBorel
open Classical

open Base (T unitDisk)
open CChainDef
open CTruncDef

/-- The component cut out by the round disk, and its image in disk coordinates,
are proper simply connected domains containing zero. -/
def chainTruncation_domains_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ r > 0, ∀ K ∈ Icc 0 (chainEndTime Ω),
      IsChainDomain (chainTruncatedComponent U r K) ∧
      IsChainDomain (chainTruncatedDisk U r K) ∧ chainTruncatedDisk U r K ⊆ unitDisk

/-- Fractional loss is continuous in the disk, including at the pole. -/
def chainFractionalGreenLoss_continuous_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ r > 0, ∀ K ∈ Icc 0 (chainEndTime Ω),
      ContinuousOn (chainFractionalGreenLoss U r K) unitDisk ∧
      MapsTo (chainFractionalGreenLoss U r K) unitDisk (Icc 0 1) ∧
      ∀ z ∈ unitDisk \ chainTruncatedDisk U r K, chainFractionalGreenLoss U r K z = 1

/-- The boundary lower limit extends the interior loss lower semicontinuously. -/
def chainDirectionalLoss_lowerSemicontinuous_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ r > 0, ∀ K ∈ Icc 0 (chainEndTime Ω),
      (∀ ξ : T, chainDirectionalLoss U r K ξ ∈ Icc 0 1) ∧
      LowerSemicontinuousOn
        (fun z : ℂ => if hz : z ∈ T then chainDirectionalLoss U r K ⟨z, hz⟩
          else chainFractionalGreenLoss U r K z) (Metric.closedBall 0 1)

/-- The fractional loss is Borel jointly in time and the interior disk point. -/
def chainFractionalGreenLoss_measurable_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ r > 0,
      Measurable (fun p : Icc 0 (chainEndTime Ω) × unitDisk =>
        chainFractionalGreenLoss U r p.1 p.2)

/-- The same Borel assertion for the loss along a boundary direction. -/
def chainDirectionalLoss_measurable_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ r > 0,
      Measurable (fun p : Icc 0 (chainEndTime Ω) × T =>
        chainDirectionalLoss U r p.1 p.2)

end Specs.YeChenExp.CTruncBorel

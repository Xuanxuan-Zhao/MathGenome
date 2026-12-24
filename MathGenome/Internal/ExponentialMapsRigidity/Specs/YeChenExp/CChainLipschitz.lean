import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChainDef
import Mathlib.Analysis.Calculus.DSlope

open scoped NNReal

open Set

namespace Specs.YeChenExp.CChainLipschitz

open Base (unitDisk)
open CChainDef

/-- The branch is characterized by its exponential on the disk and its value at zero.
The divided slope extends the quotient by the derivative at zero. -/
def chainTransition_log_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ K ∈ Icc 0 (chainEndTime Ω), ∀ L ∈ Icc 0 (chainEndTime Ω), K ≤ L →
      ∃ Q : ℂ → ℂ, D12Complex.HolomorphicOn unitDisk Q ∧ Q 0 = (↑(L - K) : ℂ) ∧
        ∀ z ∈ unitDisk, Complex.exp (-Q z) = dslope (chainTransition U K L) 0 z ∧
          0 ≤ (Q z).re ∧ ‖Q z‖ ≤ (L - K) * (1 + ‖z‖) / (1 - ‖z‖)

/-- The transition differs from the identity by at most a constant times the
elapsed time, with one constant for each compact subset of the disk. -/
def chainTransition_displacement_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ S : Set ℂ, IsCompact S → S ⊆ unitDisk →
      ∃ C : ℝ≥0, ∀ K ∈ Icc 0 (chainEndTime Ω), ∀ L ∈ Icc 0 (chainEndTime Ω),
        K ≤ L → ∀ z ∈ S, ‖chainTransition U K L z - z‖ ≤ (C : ℝ) * (L - K)

def chainInitialTransition_lipschitz_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ S : Set ℂ, IsCompact S → S ⊆ unitDisk →
      ∃ C : ℝ≥0, ∀ z ∈ S,
        LipschitzOnWith C (fun K => chainInitialTransition U K z) (Icc 0 (chainEndTime Ω))

def chainInverseChart_lipschitz_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U → ChainInverseLipschitz U (chainEndTime Ω)

end Specs.YeChenExp.CChainLipschitz

import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChainVelocity
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Green

noncomputable section

open Set Filter
open scoped Topology NNReal

namespace Specs.YeChenExp.CMarkedVariation

open Base (unitDisk)
open CChainDef
open Geometry (conformalRadius green)

/-- The marked chart and its spatial derivative are Lipschitz in time on
each compact subset of the final domain, with a common Lipschitz bound. -/
def chainMarkedChart_lipschitz_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ {A B : ℝ}, 0 ≤ A → A < B → B ≤ chainEndTime Ω →
      ∀ S : Set ℂ, IsCompact S → S ⊆ U B → ∃ C : ℝ≥0, ∀ x ∈ S,
        LipschitzOnWith C (fun t => chainChart U t x) (Icc A B) ∧
        LipschitzOnWith C (fun t => deriv (chainChart U t) x) (Icc A B)

/-- At each good interior time the marked velocity and its spatial
derivative are the locally uniform limits of the corresponding slopes. -/
def chainMarkedChart_velocity_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ {A B K : ℝ}, 0 ≤ A → A < B → B ≤ chainEndTime Ω → K ∈ Ioo A B →
      ∀ {V p : ℂ → ℂ}, D12Complex.HolomorphicOn unitDisk p →
        (∀ z ∈ unitDisk, V z = -(z * deriv (chainInitialTransition U K) z * p z)) →
        TendstoLocallyUniformlyOn
          (fun t : ℝ => fun z =>
            (chainInitialTransition U t z - chainInitialTransition U K z) / (↑(t - K) : ℂ))
          V (𝓝[≠] K) unitDisk →
        let v : ℂ → ℂ := fun z => z * p z
        TendstoLocallyUniformlyOn
          (fun t : ℝ => fun x => (chainChart U t x - chainChart U K x) / (↑(t - K) : ℂ))
          (v ∘ chainChart U K) (𝓝[≠] K) (U B) ∧
        TendstoLocallyUniformlyOn
          (fun t : ℝ => fun x =>
            (deriv (chainChart U t) x - deriv (chainChart U K) x) / (↑(t - K) : ℂ))
          (deriv (v ∘ chainChart U K)) (𝓝[≠] K) (U B)

def chainMarkedPotential_lipschitz_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ChainMarkedLipschitz U (chainEndTime Ω)

/-- The two-point rate in disk coordinates and its regular diagonal value. -/
def chainMarkedPotential_velocity_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∀ {A B K : ℝ}, 0 ≤ A → A < B → B ≤ chainEndTime Ω → K ∈ Ioo A B →
      ∀ {V p : ℂ → ℂ}, D12Complex.HolomorphicOn unitDisk p →
        (∀ z ∈ unitDisk, V z = -(z * deriv (chainInitialTransition U K) z * p z)) →
        TendstoLocallyUniformlyOn
          (fun t : ℝ => fun z =>
            (chainInitialTransition U t z - chainInitialTransition U K z) / (↑(t - K) : ℂ))
          V (𝓝[≠] K) unitDisk →
        ∀ x ∈ U B,
          let z := chainChart U K x
          let v : ℂ → ℂ := fun a => a * p a
          HasDerivAt (fun t => Real.log (conformalRadius (U t) x))
            (-((deriv v z + (star (v z) * z + star z * v z) / (1 - star z * z)).re)) K ∧
          ∀ y ∈ U B, x ≠ y →
            let w := chainChart U K y
            HasDerivAt (fun t => (green (U t) x y).toReal)
              (-(((v z - v w) / (z - w) +
                (star (v z) * w + star z * v w) / (1 - star z * w)).re)) K

/-- The two-point disk rate has the stated regular diagonal limit. -/
def chainMarkedRate_diagonal_type : Prop :=
  ∀ {v : ℂ → ℂ} {z : ℂ}, z ∈ unitDisk → DifferentiableAt ℂ v z →
    Tendsto (fun w => ((v z - v w) / (z - w) +
      (star (v z) * w + star z * v w) / (1 - star z * w)).re)
      (𝓝[≠] z)
      (𝓝 ((deriv v z + (star (v z) * z + star z * v z) / (1 - star z * z)).re))

/-- Disk rate for the elementary Loewner field in direction one. -/
def chainMarkedRate_direction_one_type : Prop :=
  ∀ {z w : ℂ}, z ∈ unitDisk → w ∈ unitDisk → z ≠ w →
    let v : ℂ → ℂ := fun a => a * ((1 + a) / (1 - a))
    ((v z - v w) / (z - w) +
      (star (v z) * w + star z * v w) / (1 - star z * w)).re =
        chainPoissonKernel z 1 * chainPoissonKernel w 1

end Specs.YeChenExp.CMarkedVariation

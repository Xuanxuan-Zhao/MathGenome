import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChainVelocity
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPoissonMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace Specs.YeChenExp.CDriving

open Base (T unitDisk)
open CChainDef

/-- The normalized arclength on the circle used by the chain. -/
abbrev chainArcMeasure_type := Measure T

def chainArcMeasure : chainArcMeasure_type := CPoissonMeasure.circleArcMeasure

/-- The Herglotz representation of the velocity, with Borel dependence on the time
and the normalized arclength convention on the exceptional set. -/
def chainDriving_type : Prop :=
  ∀ {n : ℕ} {Ω : Fin (n + 1) → Set ℂ} {U : ℝ → Set ℂ},
    IsFiniteDomainChain Ω → IsChainInterpolation Ω U →
    ∃ (E : Set ℝ) (p : ℝ → ℂ → ℂ) (ν : ChainDrivingKernel),
      MeasurableSet E ∧ E ⊆ Ioo 0 (chainEndTime Ω) ∧
      (∀ᵐ K ∂chainTimeMeasure (chainEndTime Ω), K ∈ E) ∧
      IsChainDrivingProbability ν ∧
      (∀ K ∈ E, ∃ V : ℂ → ℂ,
        D12Complex.HolomorphicOn unitDisk V ∧
        (∀ z ∈ unitDisk, V z = -(z * deriv (chainInitialTransition U K) z * p K z)) ∧
        TendstoLocallyUniformlyOn
          (fun t : ℝ => fun z =>
            (chainInitialTransition U t z - chainInitialTransition U K z) / (↑(t - K) : ℂ))
          V (𝓝[≠] K) unitDisk ∧
        TendstoLocallyUniformlyOn
          (fun h : ℝ => fun z => (chainTransition U K (K + h) z - z) / (h : ℂ))
          (fun z => -(z * p K z)) (𝓝[>] 0) unitDisk) ∧
      (∀ K : ℝ, D12Complex.HolomorphicOn unitDisk (p K) ∧ p K 0 = 1 ∧
        ∀ z ∈ unitDisk, 0 ≤ (p K z).re ∧
          p K z = ∫ ξ : T, (ξ.val + z) / (ξ.val - z) ∂ν K) ∧
      (∀ (K : ℝ) (μ : ProbabilityMeasure T),
        (∀ z ∈ unitDisk, p K z = ∫ ξ : T, (ξ.val + z) / (ξ.val - z) ∂(μ : Measure T)) →
        (μ : Measure T) = ν K) ∧
      (∀ K ∉ E, p K = (fun _ => 1) ∧ ν K = chainArcMeasure) ∧
      (∀ z ∈ unitDisk, Measurable (fun K => p K z)) ∧
      (∀ f : T → ℝ, Continuous f → Measurable (fun K => ∫ ξ, f ξ ∂ν K))

/-- The product specified by the kernel is finite, has the time interval's mass,
and integrates first in the circle coordinate. -/
def chainDrivingMeasure_integrals_type : Prop :=
  ∀ (J : ℝ) (ν : ChainDrivingKernel), IsChainDrivingProbability ν →
    IsFiniteMeasure (chainDrivingMeasure J ν) ∧
    chainDrivingMeasure J ν univ = ENNReal.ofReal J ∧
    (∀ f : ℝ × T → ℝ≥0∞, Measurable f →
      (∫⁻ y, f y ∂chainDrivingMeasure J ν) =
        ∫⁻ K, ∫⁻ ξ, f (K, ξ) ∂ν K ∂chainTimeMeasure J) ∧
    (∀ f : ℝ × T → ℝ, Integrable f (chainDrivingMeasure J ν) →
      (∫ y, f y ∂chainDrivingMeasure J ν) =
        ∫ K, ∫ ξ, f (K, ξ) ∂ν K ∂chainTimeMeasure J)

end Specs.YeChenExp.CDriving

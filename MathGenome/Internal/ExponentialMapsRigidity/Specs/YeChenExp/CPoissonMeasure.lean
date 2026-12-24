import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Poisson
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MeasureLimit
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.MeasureTheory.Measure.WithDensity

open D12Complex MeasureTheory Metric Set Filter
open scoped ENNReal Topology

noncomputable section

namespace Specs.YeChenExp.CPoissonMeasure

open Specs.YeChenExp.Base (unitDisk)

/-- Normalized arclength on the unit circle. -/
def circleArcMeasure_type := Measure Circle

def circleArcMeasure : circleArcMeasure_type :=
  (ENNReal.ofReal ((2 * Real.pi)⁻¹)) •
    Measure.map Circle.exp (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))

def circlePoissonKernel_type := ℂ → Circle → ℝ

def circlePoissonKernel : circlePoissonKernel_type :=
  fun z ξ => (1 - ‖z‖ ^ 2) / ‖(ξ : ℂ) - z‖ ^ 2

def poisson_measure_unique_type : Prop :=
  ∀ (μ ν : Measure Circle) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (∀ z ∈ unitDisk,
      (∫ ξ, circlePoissonKernel z ξ ∂μ) = ∫ ξ, circlePoissonKernel z ξ ∂ν) →
    μ = ν

def harmonic_poisson_measure_type : Prop :=
  ∀ (u : ℂ → ℝ), HarmonicOn unitDisk u → (∀ z ∈ unitDisk, 0 ≤ u z) →
    ∃! μ : Measure Circle, μ univ = ENNReal.ofReal (u 0) ∧
      ∀ z ∈ unitDisk, u z = ∫ ξ, circlePoissonKernel z ξ ∂μ

def poisson_continuous_boundary_type : Prop :=
  ∀ (φ : Circle → ℝ), Continuous φ → ∀ ξ : Circle,
    Tendsto (fun z => ∫ η, circlePoissonKernel z η * φ η ∂circleArcMeasure)
      (𝓝[unitDisk] (ξ : ℂ)) (𝓝 (φ ξ))

def poisson_measure_continuous_data_type : Prop :=
  ∀ (φ : Circle → ℝ), Continuous φ → (∀ ξ, 0 ≤ φ ξ) →
    let μ := circleArcMeasure.withDensity (fun ξ => ENNReal.ofReal (φ ξ))
    ∀ ξ : Circle,
      Tendsto (fun z => ∫ η, circlePoissonKernel z η ∂μ)
        (𝓝[unitDisk] (ξ : ℂ)) (𝓝 (φ ξ))

def herglotz_representation_type : Prop :=
  ∀ (p : ℂ → ℂ), HolomorphicOn unitDisk p → (∀ z ∈ unitDisk, 0 ≤ (p z).re) →
    p 0 = 1 →
    ∃! μ : ProbabilityMeasure Circle, ∀ z ∈ unitDisk,
      p z = ∫ ξ : Circle, ((ξ : ℂ) + z) / ((ξ : ℂ) - z) ∂(μ : Measure Circle)

def vertical_half_plane_harmonic_type : Prop :=
  ∀ (a σ : ℝ), σ ∈ ({-1, 1} : Set ℝ) → ∀ (u : ℂ → ℝ),
    let U := {z : ℂ | 0 < σ * (z.re - a)}
    HarmonicOn U u → (∀ z ∈ U, 0 ≤ u z) →
    (∀ ζ : ℂ, ζ.re = a → Tendsto u (𝓝[U] ζ) (𝓝 0)) →
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ U, u z = c * (σ * (z.re - a))

end Specs.YeChenExp.CPoissonMeasure

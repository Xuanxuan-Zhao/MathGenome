import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Harmonic
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Metric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Set Filter
open scoped BigOperators ContDiff Topology
open D12Complex (SphereCoordinate sphereCoordinate coordinateLaplacian)
open YeChenII.DiskSpec (S)
open YeChenII.GreenSpec (sphereGreen sphereChartRegion HasSphereGreen)
open YeChenII.CoverdefsSpec (IsHyperbolic hyperbolicDensityIn)

noncomputable section

namespace YeChenII.LossGradientSpec

abbrev weightedGreen_type := Set S → Finset S → (S → ℕ) → S → ℝ

/-- A weighted Green potential, using the canonical kernel with pole in the
first point argument. The empty sum is zero. -/
def weightedGreen : weightedGreen_type := fun U P n x =>
  ∑ a ∈ P, (n a : ℝ) * sphereGreen U a x

def weightedGreen_gradient_type : Prop :=
  ∀ (U : Set S) (P : Finset S) (n : S → ℕ),
    IsConnected U → IsHyperbolic U →
    (∀ a ∈ P, 0 < n a ∧ HasSphereGreen U a) →
    ∀ (c : SphereCoordinate) (z : ℂ),
      z ∈ sphereChartRegion c (U \ (P : Set S)) →
      let B := weightedGreen U P n ∘ (sphereCoordinate c).symm
      ‖fderiv ℝ B z‖ ≤ hyperbolicDensityIn c U z * Real.sinh (B z)

def weightedGreen_logCosh_laplacian_type : Prop :=
  ∀ (U : Set S) (P : Finset S) (n : S → ℕ),
    IsConnected U → IsHyperbolic U →
    (∀ a ∈ P, 0 < n a ∧ HasSphereGreen U a) →
    ∀ (c : SphereCoordinate) (z : ℂ),
      z ∈ sphereChartRegion c (U \ (P : Set S)) →
      let L := fun w => Real.log (Real.cosh (weightedGreen U P n ((sphereCoordinate c).symm w)))
      coordinateLaplacian L z ≤
        hyperbolicDensityIn c U z ^ 2 * (1 - Real.exp (-2 * L z))

/-- The regular part of the logarithmic loss has a smooth extension at
each pole, in every spherical coordinate containing that pole. -/
def weightedGreen_logCosh_regular_type : Prop :=
  ∀ (U : Set S) (P : Finset S) (n : S → ℕ),
    IsConnected U →
    (∀ a ∈ P, 0 < n a ∧ HasSphereGreen U a) →
    ∀ (a : S), a ∈ P → ∀ c : SphereCoordinate,
      a ∈ (sphereCoordinate c).source →
      let z := sphereCoordinate c a
      let B := weightedGreen U P n ∘ (sphereCoordinate c).symm
      ∃ F : ℂ → ℝ, ContDiffAt ℝ ∞ F z ∧
        F =ᶠ[𝓝[≠] z] fun w => Real.log (Real.cosh (B w)) + (n a : ℝ) * Real.log ‖w - z‖

end YeChenII.LossGradientSpec

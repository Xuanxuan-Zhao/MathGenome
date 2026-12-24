import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnergyDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Change
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch14.SubharmonicDefinition

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
open D12Complex (SphereCoordinate sphereCoordinate coordinateLaplacian SubharmonicOn)

namespace YeChenII.MeasureLaplacianSpec

open DiskSpec (S unitDisk planeArea)
open GreenSpec (sphereChartRegion)
open EnergySpec (sphereChartTest)
open GermSpec (Holomorphic degree)
open ChangeSpec (fiberMultiplicity)

/-- The positive measure representation of the planar distributional
Laplacian, normalized by (2π). -/
def HasPlanePositiveLaplacianOn (V : Set ℂ) (u : ℂ → ℝ) (μ : Measure ℂ) : Prop :=
  IsOpen V ∧ (∀ K ⊆ V, IsCompact K → μ K < ⊤) ∧
    ∀ ψ : ℂ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ψ → HasCompactSupport ψ → tsupport ψ ⊆ V →
      (∫ z in V, u z * coordinateLaplacian ψ z ∂planeArea) / (2 * Real.pi) =
        ∫ z, ψ z ∂μ

/-- Positive measure Laplacian on a spherical open set. In the weak pairing
the conformal factors of the spherical area and Laplacian cancel. -/
def HasSpherePositiveLaplacianOn (U : Set S) (u : S → ℝ) (ν : Measure S) : Prop :=
  IsOpen U ∧ (∀ K ⊆ U, IsCompact K → ν K < ⊤) ∧
    ∀ (c : SphereCoordinate) (ψ : ℂ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : ℕ∞ω) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ sphereChartRegion c U →
      (∫ z in sphereChartRegion c U,
        u ((sphereCoordinate c).symm z) * coordinateLaplacian ψ z ∂planeArea) /
          (2 * Real.pi) = ∫ p, sphereChartTest c ψ p ∂ν

/-- Count all inverse images in the Borel test set inside the unit disk. -/
def IsCountingPullback (φ : ℂ → S) (ν : Measure S) (μ : Measure ℂ) : Prop :=
  ∀ A : Set ℂ, MeasurableSet A →
    Measurable (fiberMultiplicity (A ∩ unitDisk) φ) ∧
      μ A = ∫⁻ p, fiberMultiplicity (A ∩ unitDisk) φ p ∂ν

def countingPullback_type : Prop :=
  ∀ (φ : ℂ → S), Holomorphic (M := .plane) (N := .sphere) unitDisk φ →
    (∀ z ∈ unitDisk, degree (M := .plane) (N := .sphere) φ z = 1) →
    ∀ ν : Measure S, ∃ μ : Measure ℂ, IsCountingPullback φ ν μ

def pullback_positiveLaplacian_type : Prop :=
  ∀ (U : Set S) (u : S → ℝ) (ν : Measure S) (φ : ℂ → S),
    ContinuousOn u U → HasSpherePositiveLaplacianOn U u ν →
    Holomorphic (M := .plane) (N := .sphere) unitDisk φ → MapsTo φ unitDisk U →
    (∀ z ∈ unitDisk, degree (M := .plane) (N := .sphere) φ z = 1) →
    ∃ μ : Measure ℂ, IsCountingPullback φ ν μ ∧
      HasPlanePositiveLaplacianOn unitDisk (u ∘ φ) μ ∧ SubharmonicOn unitDisk (u ∘ φ)

end YeChenII.MeasureLaplacianSpec

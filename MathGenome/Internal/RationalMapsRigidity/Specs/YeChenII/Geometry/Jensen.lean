import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch14.SubharmonicDefinition

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace YeChenII.JensenSpec

open DiskSpec (unitDisk planeArea)

/-- On the unit disk the distributional Laplacian of `u` is `2π ν`. -/
def HasDiskLaplacian (u : ℂ → ℝ) (ν : Measure ℂ) : Prop :=
  ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ unitDisk →
    (∫ z in unitDisk, u z * D12Complex.coordinateLaplacian φ z ∂planeArea) =
      (2 * Real.pi) * (∫ z in unitDisk, φ z ∂ν)

/-- The quantitative disk estimate used in the common-pole Green sum. -/
def diskJensenBound_type : Prop :=
  ∀ (u : ℂ → ℝ) (ν : Measure ℂ) [IsFiniteMeasure (ν.restrict unitDisk)]
    (ρ r : ℝ), 0 < ρ → ρ < 1 → 0 < r → r < 1 →
    D12Complex.SubharmonicOn unitDisk u →
    (∀ z ∈ unitDisk, 0 ≤ u z) →
    EqOn u 0 (Metric.ball 0 ρ) →
    HasDiskLaplacian u ν →
    let t := (1 + r) / 2
    ∀ z ∈ Metric.ball (0 : ℂ) r,
      u z ≤ (t + r) / (t - r) * Real.log (1 / ρ) * (ν unitDisk).toReal

end YeChenII.JensenSpec

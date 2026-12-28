import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology

namespace FourVolumeAnalysis.AN17.CubeDensity
noncomputable section
variable {d : ℕ}

/-- In coordinates the sup norm ball has side length r. -/
def cube (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :=
  (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' ball (WithLp.ofLp x) (r / 2)

def closedCube (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :=
  (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' closedBall (WithLp.ofLp x) (r / 2)

def densityAt (μ : Measure (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  μ.rnDeriv volume x < ∞ ∧
  Tendsto (fun r => μ (cube x r) / volume (cube x r)) (𝓝[>] 0) (𝓝 (μ.rnDeriv volume x)) ∧
  Tendsto (fun r => μ (closedCube x r) / volume (closedCube x r)) (𝓝[>] 0)
    (𝓝 (μ.rnDeriv volume x))

def pairDensitySpec : Prop :=
  ∀ {n : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (∀ᵐ x ∂volume, densityAt μ x ∧ densityAt ν x) ∧
    (∀ s, (∫⁻ x in s, μ.rnDeriv volume x ∂volume) ≤ μ s ∧
          (∫⁻ x in s, ν.rnDeriv volume x ∂volume) ≤ ν s) ∧
    ∀ x, Set.Countable {r : ℝ | μ (frontier (cube x r)) ≠ 0 ∨ ν (frontier (cube x r)) ≠ 0 ∨
      μ (frontier (closedCube x r)) ≠ 0 ∨ ν (frontier (closedCube x r)) ≠ 0}
end
end FourVolumeAnalysis.AN17.CubeDensity

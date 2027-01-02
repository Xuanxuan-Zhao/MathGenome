import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BubbleScale

noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ENNReal
namespace IndexGeometry.GEO12.BubbleScale
open HarmonicDisk Geometry BubbleBase

/-- The full gap, including its boundary circles. Monotonicity gives the
same bounds for every smaller positive s and every larger L. -/
def noNeckType : Prop :=
  ∀ (N : Manifold) [CompactSpace N] (h : RiemannianMetric N),
  ∃ d : ℝ, 0 < d ∧ ∀ (ε δ : ℝ), 0 < δ → δ < d → δ < ε / 4 →
    ∀ (u : ℕ → Plane → N) x R B μ, Parent h u x R B μ →
    ∀ α : ℝ, ε ≤ α → μ {x} = ENNReal.ofReal α →
    ∀ ρ r c v S ν, Scales h u x R α δ ρ r c →
      Child h (fun j => zoom (u j) (c j) (r j)) ε α δ B v S ν →
      ∀ q : ℝ, 0 < q → ∃ s L : ℝ, 0 < s ∧ 1 < L ∧ ∀ᶠ j in atTop,
        let U := closedBall x s \ ball (c j) (L * r j)
        mass h (u j) U ≤ ENNReal.ofReal q ∧
        ∀ y ∈ U, ∀ z ∈ U, distance h (u j y) (u j z) ≤ ENNReal.ofReal q

end IndexGeometry.GEO12.BubbleScale

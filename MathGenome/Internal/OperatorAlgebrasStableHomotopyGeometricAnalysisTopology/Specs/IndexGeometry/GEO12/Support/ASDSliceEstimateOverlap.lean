import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSlice

noncomputable section
open MeasureTheory P102.U4 P102.Sobolev
open scoped ENNReal NNReal ContDiff Matrix Matrix.Norms.Operator
namespace Specs.IndexGeometry.GEO12.ASDSliceEstimateOverlap
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Gauge
  _root_.IndexGeometry.GEO12.GaugeSpaces _root_.IndexGeometry.GEO12.GaugeBundleAtlas
  _root_.IndexGeometry.GEO12.ASDSlice
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

def overlap : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
    ∀ (P : Presentation B q),
    ∀ i l : Fin P.n, ∀ x ∈ Metric.closedBall (0 : X) 1,
      ∀ y ∈ (Ω : Set X), (P.patch i).param y = (P.patch l).param x →
      ∀ V : Set X, IsOpen V → y ∈ V → V ⊆ (Ω : Set X) →
      ∃ U : Set X, ∃ D : ℝ, IsOpen U ∧ x ∈ U ∧ 0 ≤ D ∧
      ∀ u : Maps P, LogSection P u → ∀ N : ℝ, 0 ≤ N →
      (∀ j k α, (eLpNorm (sobolevDerivative (u i j k) α) (q : ℝ≥0∞) (μ.restrict V)).toReal ≤ N) →
      ∀ j k α, (eLpNorm (sobolevDerivative (u l j k) α) (q : ℝ≥0∞) (μ.restrict U)).toReal ≤ D * N

end Specs.IndexGeometry.GEO12.ASDSliceEstimateOverlap

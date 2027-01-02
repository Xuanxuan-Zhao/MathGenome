import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeCompact

noncomputable section
set_option synthInstance.maxSize 4096
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open Set MeasureTheory
namespace Specs.IndexGeometry.GEO12.GaugeCurvatureSup
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.BoundaryHodge
open _root_.IndexGeometry.GEO12.GaugeCompact

def bound : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : Metrics T)
    (r : ℕ) (G : StructureGroup r),
  ∃ δ B : ℝ, 0 < δ ∧ ∀ t (A : X → One r),
    PotentialOn G ball A → YMEquation m t A → Integrable (mass m t G A) μ →
    (∫ x, mass m t G A x ∂μ) < δ →
    ∀ x ∈ Metric.ball (0 : X) (3/4), ∀ i j u v, ‖field A x i j u v‖ ≤ B
end Specs.IndexGeometry.GEO12.GaugeCurvatureSup

import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD02_05

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.Concentration
open _root_.IndexGeometry.GEO12.BoundaryHodge _root_.IndexGeometry.GEO12.GaugeCompact

def ballRepresentationType : Prop :=
  ∀ {M : Manifold}, Closed M → M.dim = 4 → ∀ {g : RiemannianMetric M}
    {r : ℕ} {G : StructureGroup r} (s : Solution g G) (c : LocalChart M),
    c.e.source = Metric.ball (0 : X) 1 → ContinuousOn c.e (Metric.closedBall (0 : X) 1) →
    ∃ (a : X → One r) (u : M → M → Mat r), Represents s c u a
end Specs.IndexGeometry.GEO12

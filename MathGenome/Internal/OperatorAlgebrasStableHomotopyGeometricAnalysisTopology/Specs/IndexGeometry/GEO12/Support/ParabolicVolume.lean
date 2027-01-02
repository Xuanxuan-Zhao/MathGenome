import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Heat

namespace Specs.IndexGeometry.GEO12.Parabolic.Reference
open _root_.IndexGeometry.GEO12

def volume_exists : Prop :=
  ∀ {M : Manifold}, Closed M → 0 < M.dim → ∀ g : RiemannianMetric M,
    Nonempty (Heat.Volume g)

end Specs.IndexGeometry.GEO12.Parabolic.Reference

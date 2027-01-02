import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

open IndexGeometry.GEO12
namespace Specs.IndexGeometry.GEO12.ReducedVolumes

def existsVolume : Prop :=
  ∀ (M : Manifold), ConnectedSpace M → M.model.boundary M = ∅ →
    ∀ m : RiemannianMetric M, Nonempty (RicciFlow.Volume m)

end Specs.IndexGeometry.GEO12.ReducedVolumes

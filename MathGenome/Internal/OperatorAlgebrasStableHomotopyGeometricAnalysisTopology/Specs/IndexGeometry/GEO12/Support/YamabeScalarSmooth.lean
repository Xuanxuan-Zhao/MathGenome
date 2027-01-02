import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeRegular

namespace IndexGeometry.GEO12.YamabeScalarSmooth
local instance (M : Manifold) : MeasurableSpace M := borel M

def scalarSmoothType : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M → 3 ≤ M.dim →
  ∀ (g : RiemannianMetric M) (d : PositiveDensity M), d.value = Geometry.volumeDensity g →
  ∀ (_ν : Sobolev.DensityMeasure d), ScalarOn M Set.univ (Geometry.scalar g)

end IndexGeometry.GEO12.YamabeScalarSmooth

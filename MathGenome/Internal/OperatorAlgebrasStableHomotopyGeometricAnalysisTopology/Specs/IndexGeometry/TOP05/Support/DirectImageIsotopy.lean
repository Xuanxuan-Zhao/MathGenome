import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DirectImage

namespace IndexGeometry.TOP05.DirectImageIsotopySpec
open IndexGeometry.GEO12 DirectImageSpec IndexNormalSpec

def result : Prop :=
  ∀ (M : Manifold), Closed M → ∀ (g : RiemannianMetric M)
    [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)] (F : Family M g),
    Formula F → Isotopy F

end IndexGeometry.TOP05.DirectImageIsotopySpec

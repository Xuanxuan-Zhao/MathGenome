import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DirectImage

open IndexGeometry.GEO12
namespace IndexGeometry.TOP05.DirectImageStableSpec
open DirectImageSpec

def result : Prop :=
  ∀ (M : Manifold), Closed M → ∀ (g : RiemannianMetric M)
    [LocallyCompactSpace (Cot M g)] [T2Space (Cot M g)] (F : Family M g),
    Formula F → Stable F

end IndexGeometry.TOP05.DirectImageStableSpec

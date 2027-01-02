import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DirectImage

open IndexGeometry.GEO12
namespace IndexGeometry.TOP05.DirectImageProductsSpec
open IndexNormalSpec DirectImageSpec

def products : Prop := ProductTubes

def stabilized : Prop :=
  ∀ {M : Manifold} {n : ℕ} (i : M → V n), Embedded i →
    ∀ r : ℕ, Embedded (stabilize r i)

end IndexGeometry.TOP05.DirectImageProductsSpec

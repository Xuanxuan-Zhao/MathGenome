import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Intersections

namespace IndexGeometry.TOP08.IntersectionDualitySpec
open IntersectionSpec GEO12 Geometry JointTopology.Homotopy.HCover.Spec

def dualExists : Prop :=
  ∀ (M : Space) [ConnectedSpace M] (b : M) (o : GEO12.Orientation M)
    (p q : ℕ) (h : p + q = M.dim) (y : Cn (Total b) q),
    cycle y → ∃ φ, Dual o h y φ

end IndexGeometry.TOP08.IntersectionDualitySpec

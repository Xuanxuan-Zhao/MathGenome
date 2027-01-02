import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Intersections

namespace IndexGeometry.TOP08.IntersectionReciprocitySpec
open IntersectionSpec GEO12 Geometry JointTopology.Homotopy.HCover.Spec

def swap : Prop :=
  ∀ (M : Space) [ConnectedSpace M] (b : M) (o : GEO12.Orientation M)
    (p q : ℕ) (h : p+q=M.dim) (x : Cn (Total b) p) (y : Cn (Total b) q),
    cycle x → cycle y → ∀ φ ψ, Dual o h y φ → Dual o ((Nat.add_comm q p).trans h) x ψ →
      φ x = (-1 : ℤ)^(p*q) * ψ y

end IndexGeometry.TOP08.IntersectionReciprocitySpec

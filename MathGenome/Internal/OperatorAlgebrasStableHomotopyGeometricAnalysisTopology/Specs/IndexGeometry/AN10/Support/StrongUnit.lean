import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Star

namespace IndexGeometry.AN10.StrongUnit.Spec
open IndexGeometry.AN10.Star.Spec Filter Topology
universe u v w

/-- Strong operator convergence to the identity, expressed on every vector. -/
def StrongConvergence : Prop :=
  ∀ (A : Type u) [NonUnitalCStarAlgebra A]
    (H : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Representation A H), Nondegenerate A H π →
    ∀ (ι : Type w) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
      (e : ι → A), ApproximateUnit A ι e →
      ∀ x : H, Tendsto (fun i => π (e i) x) atTop (𝓝 x)

end IndexGeometry.AN10.StrongUnit.Spec

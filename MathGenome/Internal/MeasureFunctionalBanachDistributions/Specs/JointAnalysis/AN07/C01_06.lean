import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Hilbert.Projection

namespace JointAnalysis.AN07.C01_06.Spec

open ExpandedFA.Hilbert.Projection.Spec
universe u v

/-- The common real-convex projector selects the unique nearest point,
characterized by the real part of the inner product, and is nonexpansive. -/
def NearestPoints : Prop :=
  ExistsUniqueNearestPoint.{u,v} ∧
  ConvexProjectionSpec.{u,v} ∧
  MinimizerIffVariational.{u,v} ∧
  EqConvexProjectionIffVariational.{u,v} ∧
  ConvexProjectionNonexpansive.{u,v}

/-- Unique orthogonal coordinates and the self-adjoint linear projection,
identified with the nearest-point map on the underlying set. -/
def OrthogonalDecomposition : Prop :=
  ClosedSubspaceDecomposition.{u,v} ∧
  ClosedSubspaceProjection.{u,v} ∧
  OrthogonalProjectionEqConvexProjection.{u,v}

def DoubleOrthogonal : Prop :=
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (L : Submodule 𝕜 H), L.orthogonal.orthogonal = L.topologicalClosure

end JointAnalysis.AN07.C01_06.Spec

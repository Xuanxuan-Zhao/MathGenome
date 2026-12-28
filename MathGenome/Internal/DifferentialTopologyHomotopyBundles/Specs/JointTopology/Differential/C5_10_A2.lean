import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DOne

namespace JointTopology.LowDimension
open SmoothManifolds ModelData RegularLevelData
universe u

def oneManifoldType : Prop := JointTopology.One.classificationType.{u}

def closedSurfaceType : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold 2 a M), IsClosedManifold S →
      ∃ T : Manifold 4 .euclidean (Euclidean 4), HasStandardEuclideanChart T ∧
        ∃ f : M → Euclidean 4, IsSmoothEmbedding S T f

end JointTopology.LowDimension

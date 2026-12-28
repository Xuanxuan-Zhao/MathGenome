import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.WeakWhitney

namespace JointTopology.Contracts
open SmoothManifolds ModelData RegularLevelData

/-- Closed connected case of strong Whitney embedding, paper.tex 3656–3670. -/
def closedEmbeddingType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    (S : Manifold m a M), IsClosedManifold S → 3 ≤ m →
    ∃ T : Manifold (2*m) .euclidean (Euclidean (2*m)), HasStandardEuclideanChart T ∧
      ∃ f : M → Euclidean (2*m), IsSmoothEmbedding S T f

end JointTopology.Contracts

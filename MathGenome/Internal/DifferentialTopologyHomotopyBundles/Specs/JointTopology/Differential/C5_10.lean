import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.WeakWhitney

namespace JointTopology.Differential
open SmoothManifolds ModelData RegularLevelData
universe u

/-- Strong Whitney embedding, TOP02-5.10. -/
def strongEmbeddingType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m a M), IsBoundaryless S → 1 ≤ m →
    ∃ T : Manifold (2*m) .euclidean (Euclidean (2*m)), HasStandardEuclideanChart T ∧
      ∃ f : M → Euclidean (2*m), IsSmoothEmbedding S T f

end JointTopology.Differential

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Smooth

namespace Specs.JointGeometry.GEO13_Embedding

open _root_.JointGeometry.Smooth (Manifold IsSmoothEmbedding)
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData (Euclidean)
open _root_.SmoothManifolds.EmbeddedData (euclideanChart)

universe u

/-- A compact smooth manifold, with either ordinary model kind, has a smooth
embedding into each Euclidean space of dimension at least twice its dimension
plus one. The ambient atlas contains the global standard coordinate chart. -/
def compactEuclideanEmbeddingType : Prop :=
  ∀ {n q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : Manifold n a M), 2 * n + 1 ≤ q →
    ∃ T : Manifold q .euclidean (Euclidean q),
      euclideanChart q ∈ T.smoothStructure.val ∧
      ∃ j : M → Euclidean q, IsSmoothEmbedding S T j

end Specs.JointGeometry.GEO13_Embedding

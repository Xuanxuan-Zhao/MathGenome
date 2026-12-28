import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

namespace JointTopology.QuadraticFaces
open SmoothManifolds ModelData HandleData Topology Set
universe u

def realizeType : Prop :=
  ∀ {d : ℕ} (L : Closed.{u} d) {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Y] [CompactSpace Z] (S : Manifold (d+1) .halfSpace Y)
    (i : L.X → Y) (j : Z → Y), IsEmbedding i → IsEmbedding j →
    Disjoint (range i) (range j) → range i ∪ range j = boundary S →
    (∀ x, matchesAt (charts L.smooth) (charts S) i x) →
    ∃ (T : Manifold d .euclidean Z) (ht : IsClosedManifold T),
      (∀ z, matchesAt (charts T) (charts S) j z) ∧
      let W : Body (d+1) := ⟨Y, .halfSpace, S⟩
      let M : Closed d := ⟨⟨Z, .euclidean, T⟩, ht⟩
      ∃ (F : Face W L) (G : Face W M), F.map = i ∧ G.map = j ∧
        Disjoint (range F.incl) (range G.incl) ∧ range F.incl ∪ range G.incl = univ
end JointTopology.QuadraticFaces

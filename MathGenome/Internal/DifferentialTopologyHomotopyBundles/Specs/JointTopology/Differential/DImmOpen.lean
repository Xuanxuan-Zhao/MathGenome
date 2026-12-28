import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMapTopology

namespace JointTopology.ImmOpenContracts
open SmoothManifolds SmoothManifolds.ModelData Topology Filter
universe u v

def stability : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [CompactSpace M]
    (S : Manifold m a M) (T : Manifold n b N) (f : SmoothMaps S T),
    IsSmoothImmersion S T f.val →
    letI := mapTopology S T 1
    ∃ D : Set (M × M), IsOpen D ∧ (∀ x, (x,x) ∈ D) ∧
      ∀ᶠ g in 𝓝 f, IsSmoothImmersion S T g.val ∧
        (∀ x y, (x,y) ∈ D → g.val x = g.val y → x = y) ∧
        (IsSmoothEmbedding S T f.val → IsSmoothEmbedding S T g.val)

end JointTopology.ImmOpenContracts

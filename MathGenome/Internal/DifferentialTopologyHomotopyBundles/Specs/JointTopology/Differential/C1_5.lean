import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMapTopology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.TransverseTest

namespace JointTopology.Differential
open SmoothManifolds SmoothManifolds.ModelData Topology
universe u

def relativeTransversalityType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) {s : Set N} (R : Manifold k c s),
    CompactSpace M → IsBoundaryless T → IsClosed s → IsBoundaryless R →
    IsSmoothEmbedding R T Subtype.val →
    ∀ (f : M → N) (hf : IsSmooth S T f) (C : Set M), IsClosed C →
    IsTransverseOn S T R f C → IsBoundaryTransverseOn S T R f C →
    ∀ W ∈ @nhds _ (smoothTopology S T) (show SmoothMaps S T from ⟨f,hf⟩),
      ∃ g : SmoothMaps S T, g ∈ W ∧ IsTransverse S T R g.val ∧
        IsBoundaryTransverse S T R g.val ∧
        ∃ V : Set M, IsOpen V ∧ C ⊆ V ∧ Set.EqOn g.val f V ∧
          ∃ H : unitInterval × M → N, IsSmoothHomotopy S T f g.val H ∧
            (∀ t x, x ∈ V → H (t,x) = f x) ∧
            ∀ t, ∃ h : SmoothMaps S T, h ∈ W ∧ ∀ x, h.val x = H (t,x)

end JointTopology.Differential

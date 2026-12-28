import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMapTopology
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.TransverseTest

namespace JointTopology.Contracts
open SmoothManifolds SmoothManifolds.ModelData Topology
universe u v

def finiteRelativeType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N), CompactSpace M → IsBoundaryless T →
    ∀ (f : M → N) (hf : IsSmooth S T f) (C : Set M), IsClosed C →
    ∀ {ι : Type v} [Finite ι] {k : ι → ℕ} {c : ι → ModelKind}
      {s : ι → Set N} (R : ∀ i, Manifold (k i) (c i) (s i)),
    (∀ i, IsClosed (s i) ∧ IsBoundaryless (R i) ∧ IsSmoothEmbedding (R i) T Subtype.val ∧
      IsTransverseOn S T (R i) f C ∧ IsBoundaryTransverseOn S T (R i) f C) →
    ∀ W ∈ @nhds _ (smoothTopology S T) (show SmoothMaps S T from ⟨f,hf⟩),
    ∃ g : SmoothMaps S T, g ∈ W ∧
      (∀ i, IsTransverse S T (R i) g.val ∧ IsBoundaryTransverse S T (R i) g.val) ∧
      ∃ V : Set M, IsOpen V ∧ C ⊆ V ∧ Set.EqOn g.val f V ∧
      ∃ H : unitInterval × M → N, IsSmoothHomotopy S T f g.val H ∧
        (∀ t x, x ∈ V → H (t,x) = f x) ∧
        ∀ t, ∃ h ∈ W, ∀ x, (h : SmoothMaps S T).val x = H (t,x)

end JointTopology.Contracts

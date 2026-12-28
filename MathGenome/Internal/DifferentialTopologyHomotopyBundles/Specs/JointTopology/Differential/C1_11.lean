import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth

namespace JointTopology.Contracts
open SmoothManifolds SmoothManifolds.ModelData Set
universe u v

/-- TOP02-1.11. One compact set works simultaneously at all times. -/
def isotopyExtensionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (S : Manifold m a M) (T : Manifold n b N)
    (H : unitInterval × M → N), IsClosedManifold S → IsBoundaryless T →
    IsEmbeddingIsotopy S T H → ∀ W : Set N, IsOpen W → range H ⊆ W →
    ∃ Φ : unitInterval × N → N, IsAmbientIsotopy T Φ ∧
      (∀ t x, Φ (t, H (0,x)) = H (t,x)) ∧
      ∃ K : Set N, IsCompact K ∧ K ⊆ W ∧ ∀ t y, y ∉ K → Φ (t,y) = y

end JointTopology.Contracts

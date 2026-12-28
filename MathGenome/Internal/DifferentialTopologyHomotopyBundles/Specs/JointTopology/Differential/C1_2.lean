import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.DTransversality

namespace JointTopology.Differential
open SmoothManifolds SmoothManifolds.ModelData
universe u v

def closedFailuresType : Prop :=
  ∀ {m n k : ℕ} {a b c : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (A : Manifold m a M) (T : Manifold n b N) {s : Set N} (R : Manifold k c s)
    (f : M → N), IsSmooth A T f → IsClosed s → IsBoundaryless R →
    IsSmoothEmbedding R T Subtype.val →
    IsClosed {x | ¬ IsTransverseAt A T R f x} ∧
    IsClosed {x | ¬ IsBoundaryTransverseAt A T R f x}

end JointTopology.Differential

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch03.RegularLevels
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch04.GoodProjections

namespace JointTopology.Contracts.WeakWhitney
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.RegularLevelData SmoothManifolds.GoodProjectionData
universe u v

def toSmoothImmersionType : Prop :=
  ∀ {n q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold n a M) (T : Manifold q .euclidean (Euclidean q)) (f : M → Euclidean q),
    HasStandardEuclideanChart T → IsEuclideanImmersion S f → IsSmoothImmersion S T f

def existsProperEmbeddingType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : Manifold n a M),
    ∃ T : Manifold (2*n+1) .euclidean (Euclidean (2*n+1)), HasStandardEuclideanChart T ∧
      ∃ f : M → Euclidean (2*n+1), IsSmoothEmbedding S T f ∧ IsProper f ∧ IsClosed (Set.range f)

def existsImmersionType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] (S : Manifold n a M),
    ∃ T : Manifold (2*n) .euclidean (Euclidean (2*n)), HasStandardEuclideanChart T ∧
      ∃ f : M → Euclidean (2*n), IsSmoothImmersion S T f

def closedRangeType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] (S : Manifold m a M) (T : Manifold n b N)
    (f : M → N), IsSmoothEmbedding S T f → IsProper f → IsClosed (Set.range f)

def compactEmbeddingType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [CompactSpace M]
    (S : Manifold m a M) (T : Manifold n b N) (f : M → N),
    IsSmoothImmersion S T f → Function.Injective f → IsSmoothEmbedding S T f

end JointTopology.Contracts.WeakWhitney

import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses

/-! The global proper and compact embedding criteria of GEO-06 C06.02. -/

namespace Specs.Geo06.ProperImmersionEmbedding

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData
open Specs.Geo06.ManifoldMapClasses

universe u v

/-- A continuous map with compact preimages of compact sets is closed when
its target is an ordinary manifold. -/
def proper_isClosedMapType : Prop :=
  ∀ {n : ℕ} {b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (_T : TopologicalManifold n b N) (f : M → N),
    Continuous f → IsProperValue f → IsClosedMap f

/-- A continuous map from a compact space to a Hausdorff space is proper
in the compact-preimage sense. -/
def compact_isProperType : Prop :=
  ∀ {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    [CompactSpace M] [T2Space N] (f : M → N),
    Continuous f → IsProperValue f

/-- The embedding retains the regularity of the map on the given atlases. -/
def proper_injective_immersionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)} {r : ℕ∞},
    1 ≤ r → IsContDiffAtlas r A → IsContDiffAtlas r B →
    ∀ (f : M → N), ManifoldContDiff r A B f → Function.Injective f →
      IsImmersionValue A B f → IsProperValue f →
      IsContDiffEmbeddingValue A B f r ∧ IsClosed (Set.range f)

/-- An injective immersion from a compact manifold has closed image and
is an embedding at its given regularity. -/
def compact_injective_immersionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [CompactSpace M]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)} {r : ℕ∞},
    1 ≤ r → IsContDiffAtlas r A → IsContDiffAtlas r B →
    ∀ (f : M → N), ManifoldContDiff r A B f → Function.Injective f →
      IsImmersionValue A B f →
      IsContDiffEmbeddingValue A B f r ∧ IsClosed (Set.range f)

def proper_injective_smooth_immersionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N),
    IsSmoothMap S T f → Function.Injective f →
      IsImmersionValue S.smoothStructure.val T.smoothStructure.val f → IsProperValue f →
      IsSmoothEmbeddingValue S T f ∧ IsClosed (Set.range f)

def compact_injective_smooth_immersionType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] [CompactSpace M]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (f : M → N),
    IsSmoothMap S T f → Function.Injective f →
      IsImmersionValue S.smoothStructure.val T.smoothStructure.val f →
      IsSmoothEmbeddingValue S T f ∧ IsClosed (Set.range f)

end Specs.Geo06.ProperImmersionEmbedding

import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses

namespace Specs.Geo06.ImmersionLocalEmbedding

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData
open Specs.Geo06.ManifoldMapClasses (IsImmersionValue IsContDiffEmbeddingValue)

universe u v

/-- The local assertion of C06.02, using the given atlas on the open source
submanifold and the subspace topology on the image in the original target. -/
def local_embeddingType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    (r : ℕ∞), 1 ≤ r →
    ∀ {A : Set (ModelChart m a M)} {B : Set (ModelChart n b N)},
    IsContDiffAtlas r A → IsContDiffAtlas r B →
    ∀ f : M → N, ManifoldContDiff r A B f → IsImmersionValue A B f →
    ∀ p : M, ∃ (U : Set M) (hU : IsOpen U), p ∈ U ∧
      IsContDiffAtlas r (openSubsetAtlas A U hU) ∧
      IsContDiffEmbeddingValue (openSubsetAtlas A U hU) B (fun x : U => f x.val) r

end Specs.Geo06.ImmersionLocalEmbedding

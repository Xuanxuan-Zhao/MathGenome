import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.WhitneyProjectionDirections
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.EmbeddedComparison

/-! The proper embedding clause of GEO-06 C06.09. -/

namespace Specs.Geo06.WhitneyProperEmbedding

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open Specs.Geo06.ManifoldMapClasses (IsContDiffEmbeddingValue IsProperValue)
open Specs.Geo06.SmoothAtlases (MixedSmoothManifoldValue)
open Specs.Geo06.WhitneyProjectionDirections (IsMixedContDiffImmersionIntoValue)

universe u

/-- Every ordinary smooth manifold admits a proper smooth embedding into
Euclidean space of dimension (2n+1). -/
def exists_proper_embeddingType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M),
    ∃ e : M → Euclidean (2 * n + 1),
      IsContDiffEmbeddingValue S.smoothStructure.val
        {SmoothManifolds.EmbeddedData.euclideanChart (2 * n + 1)} e ⊤ ∧ IsProperValue e

/-- For a mixed atlas the embedding is smooth with injective full tangent
derivatives in the original charts, and is a homeomorphism onto its image. -/
def exists_mixed_proper_embeddingType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : MixedSmoothManifoldValue n M),
    ∃ e : M → Euclidean (2 * n + 1),
      IsMixedContDiffImmersionIntoValue ⊤ S.smoothStructure.val e ∧
      Function.Injective e ∧ IsProperValue e ∧
      (∃ H : M ≃ₜ Set.range e, ∀ x, (H x).val = e x)

end Specs.Geo06.WhitneyProperEmbedding

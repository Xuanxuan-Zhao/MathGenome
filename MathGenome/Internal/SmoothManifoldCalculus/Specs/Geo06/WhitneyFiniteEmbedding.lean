import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.WhitneyProjectionDirections
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Tangent.EmbeddedComparison

/-! The finite-dimensional, bounded-distance stage of GEO-06 C06.09. -/

namespace Specs.Geo06.WhitneyFiniteEmbedding

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open Specs.Geo06.ManifoldMapClasses
open Specs.Geo06.WhitneyProjectionDirections
open Specs.Geo06.SmoothAtlases (MixedSmoothManifoldValue)

universe u

/-- The reference line is the span of a nonzero vector. The same radius
bounds the distance to this line for every point of the embedded image. -/
def exists_finite_proper_embeddingType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : SmoothManifold n a M),
    ∃ e : M → Euclidean (4 * n + 3),
      IsContDiffEmbeddingValue S.smoothStructure.val
        {SmoothManifolds.EmbeddedData.euclideanChart (4 * n + 3)} e ⊤ ∧
      IsProperValue e ∧
      ∃ v : Euclidean (4 * n + 3), v ≠ 0 ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, ∃ t : ℝ, ‖e x - t • v‖ ≤ C

/-- The immersion and smoothness tests apply in every chart of the original
mixed atlas, with the full coordinate tangent space at boundary points. -/
def exists_mixed_finite_proper_embeddingType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : MixedSmoothManifoldValue n M),
    ∃ e : M → Euclidean (4 * n + 3),
      IsMixedContDiffImmersionIntoValue ⊤ S.smoothStructure.val e ∧
      Function.Injective e ∧ IsProperValue e ∧
      (∃ H : M ≃ₜ Set.range e, ∀ x, (H x).val = e x) ∧
      ∃ v : Euclidean (4 * n + 3), v ≠ 0 ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, ∃ t : ℝ, ‖e x - t • v‖ ≤ C

end Specs.Geo06.WhitneyFiniteEmbedding

import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.WhitneyProperEmbedding
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The compact approximation clause of C06.09. -/
namespace Specs.Geo06.WhitneyCompactApproximation

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.EmbeddedData
open Specs.Geo06.ManifoldMapClasses (IsContDiffEmbeddingValue)
open Specs.Geo06.ManifoldMaps (mixedManifoldContDiffAtValue)
open Specs.Geo06.SmoothAtlases (MixedSmoothManifoldValue)
open Specs.Geo06.WhitneyProjectionDirections (IsMixedContDiffImmersionIntoValue)
open scoped ENNReal

universe u

/-- Uniform approximation by smooth embeddings into the same Euclidean space,
with the ordinary Euclidean norm on the coordinate differences. -/
def compact_embedding_approximationType : Prop :=
  ∀ {n q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold n a M), 2 * n + 1 ≤ q →
    ∀ f : M → Euclidean q, ManifoldContDiff ⊤ S.smoothStructure.val {euclideanChart q} f →
    ∀ ε : ℝ, 0 < ε → ∃ g : M → Euclidean q,
      IsContDiffEmbeddingValue S.smoothStructure.val {euclideanChart q} g ⊤ ∧
      ∀ x, ‖(WithLp.toLp 2 (g x - f x) : EuclideanSpace ℝ (Fin q))‖ < ε

/-- The same approximation on the original mixed atlas, allowing Euclidean and
half-space charts together. The immersion uses the full tangent derivatives. -/
def mixed_compact_embedding_approximationType : Prop :=
  ∀ {n q : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : MixedSmoothManifoldValue n M), 2 * n + 1 ≤ q →
    ∀ f : M → Euclidean q,
      (∀ x, mixedManifoldContDiffAtValue ⊤ S.smoothStructure.val
        {⟨.euclidean, euclideanChart q⟩} f x) →
    ∀ ε : ℝ, 0 < ε → ∃ g : M → Euclidean q,
      IsMixedContDiffImmersionIntoValue ⊤ S.smoothStructure.val g ∧
      Function.Injective g ∧ (∃ H : M ≃ₜ Set.range g, ∀ x, (H x).val = g x) ∧
      ∀ x, ‖(WithLp.toLp 2 (g x - f x) : EuclideanSpace ℝ (Fin q))‖ < ε

end Specs.Geo06.WhitneyCompactApproximation

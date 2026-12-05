import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.WhitneyProperEmbedding
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothAtlases
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.WhitneyProjectionDirections
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.ProperWhitney

namespace Geo06.WhitneyProperEmbedding

open Specs.Geo06.WhitneyProperEmbedding
open Specs.Geo06.WhitneyProjectionDirections
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
open _root_.SmoothManifolds.GoodProjectionData (IsEuclideanImmersion)
open Set

universe u

/-- The pinned immersion tests both smoothness and the full ambient
coordinate derivative in every chart of the given structure. -/
private theorem immersionInto_of_euclideanImmersion
    {n q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {e : M → Euclidean q}
    (he : IsEuclideanImmersion S e) :
    IsContDiffImmersionIntoValue ⊤ S.smoothStructure.val e :=
  (WhitneyProjectionDirections.euclidean_immersion_iff le_top).mpr
    ⟨he.1, fun p c hc hp => he.2 c hc p hp⟩

theorem exists_proper_embedding : exists_proper_embeddingType.{u} := by
  intro n a M _ S
  obtain ⟨e, he, hi, hp, hh⟩ := _root_.SmoothManifolds.ProperWhitney.exists_proper_embedding S
  obtain ⟨hs, hm⟩ := (WhitneyProjectionDirections.euclidean_immersion_iff_manifold
    S.smoothStructure.property.1 (show (1 : ℕ∞) ≤ ⊤ from le_top)).mp
    (immersionInto_of_euclideanImmersion he)
  exact ⟨e, ⟨⟨hm, hi, hh⟩, hs⟩, hp⟩

theorem exists_mixed_proper_embedding : exists_mixed_proper_embeddingType.{u} := by
  intro n M _ S
  obtain ⟨Q, hQ, hQdiff, _⟩ := SmoothAtlases.exists_modelChange n
  let B := Specs.Geo06.SmoothAtlases.chartToHalfSpace Q '' S.smoothStructure.val
  have hB : IsContDiffAtlas ⊤ B :=
    (SmoothAtlases.isMixedContDiffAtlas_iff_halfSpace hQ (hQdiff ⊤) _).mp
      S.smoothStructure.property.1
  let T : SmoothManifold n .halfSpace M :=
    ⟨⟨S.hausdorff, S.secondCountable, B, hB.1⟩,
      ⟨maximalExtension ⊤ B, SmoothManifolds.maximalExtension_isMaximal hB⟩⟩
  obtain ⟨e, he, hi, hp, hh⟩ := _root_.SmoothManifolds.ProperWhitney.exists_proper_embedding T
  have heT := immersionInto_of_euclideanImmersion he
  have heB : IsContDiffImmersionIntoValue ⊤ B e :=
    ⟨heT.1, fun p c hc => heT.2 p c (SmoothManifolds.subset_maximalExtension hB hc)⟩
  exact ⟨e, (WhitneyProjectionDirections.mixed_immersion_iff_halfSpace
    hQ (hQdiff ⊤) le_top).mpr heB, hi, hp, hh⟩

end Geo06.WhitneyProperEmbedding

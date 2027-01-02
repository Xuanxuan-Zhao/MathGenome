import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_3

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapClassData
open SmoothManifolds.EuclideanTubularData SmoothManifolds.EmbeddedData
namespace IndexGeometry.TOP05.CollapseDominationSpec
open ConvolutionSpec OrthogonalComparison OrthogonalSpec LevelSpec DiagonalSpec AtiyahSpec

def dominated (K : Spaces.Objects.{0}) : Prop :=
  ∃ (L : Spaces.Objects.{0}) (h : IsSpectrum (free 0 L)),
    (∀ O : Sp.{0}, IsInitial O → ∀ f : O ⟶ (⟨free 0 L,h⟩ : Sp), cof orth f) ∧
    ∃ (i : BasedMap K.val L.val) (r : BasedMap L.val K.val),
      (r.comp i).hom.HomotopicRel (BasedMap.id K.val).hom {K.val.point}

def result : Prop :=
  ∀ {n : ℕ} {M : Type} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold n .euclidean M) {q : ℕ}
    (U : SmoothManifold q .euclidean (Euclidean q)),
    euclideanChart q ∈ U.smoothStructure.val →
    ∀ j : M → Euclidean q, IsSmoothEmbedding S U j →
    ∀ (_ : Tubes S j) (X : Suspension M) (T : Suspension (NormalTotal S j))
      (R : Suspension (Euclidean q)),
      dominated X.space ∧ dominated T.space ∧ dominated R.space

end IndexGeometry.TOP05.CollapseDominationSpec

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Embedding
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Smooth
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.WhitneyCompactApproximation

namespace JointGeometry.Smooth

open Specs.JointGeometry.GEO13_Embedding (compactEuclideanEmbeddingType)
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.AtlasData (IsContDiffAtlas)
open SmoothManifolds.EmbeddedData (euclideanChart)
open SmoothManifolds.MapData (ManifoldContDiff)
open SmoothManifolds.MapClasses (smoothAtlas_contDiff_one)
open Set

universe u

theorem compactEuclideanEmbedding : compactEuclideanEmbeddingType.{u} := by
  intro n q a M _ _ S hq
  have hzero : ManifoldContDiff ⊤ S.smoothStructure.val {euclideanChart q}
      (fun _ : M => (0 : Euclidean q)) := by
    intro p
    refine ⟨continuousAt_const, fun e _ d _ _ _ => ?_⟩
    exact ⟨univ, isOpen_univ, mem_univ _, fun _ => (d 0).val,
      contDiff_const.contDiffOn, Filter.EventuallyEq.rfl⟩
  obtain ⟨j, ⟨⟨hjImm, hjInj, hjHomeo⟩, hjSmooth⟩, _⟩ :=
    Geo06.WhitneyCompactApproximation.compact_embedding_approximation S hq _ hzero 1 zero_lt_one
  obtain ⟨T, hT⟩ := euclideanAtlasExists q
  have hsource (y : Euclidean q) : y ∈ (euclideanChart q).source := mem_univ y
  have hj : IsSmoothMap S T j := by
    intro p
    obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
    exact (SmoothManifolds.manifoldContDiffAt_iff_oneChart ⊤ _ _
      S.smoothStructure.property.1 T.smoothStructure.property.1 j p).mpr
      ⟨(hjSmooth p).1, e, he, euclideanChart q, hT, hp, hsource (j p),
        (hjSmooth p).2 e he _ rfl hp (hsource (j p))⟩
  refine ⟨T, hT, j, hj, hjInj, ?_, hjHomeo⟩
  have hsingleton : IsContDiffAtlas 1 {euclideanChart q} := by
    refine ⟨fun y => ⟨_, rfl, hsource y⟩, ?_⟩
    intro e he d hd
    obtain rfl : e = euclideanChart q := mem_singleton_iff.mp he
    obtain rfl : d = euclideanChart q := mem_singleton_iff.mp hd
    exact (smoothAtlas_contDiff_one T).2 _ hT _ hT
  have hj₁ := SmoothManifolds.manifoldContDiff_of_le ⊤ 1 _ _ j le_top hj
  intro p
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  -- Both immersions are tested by the same full coordinate derivative.
  exact (SmoothManifolds.MapClasses.chart_invariants S T j hj₁ p e (euclideanChart q)
    he hT hp (hsource (j p))).2.1.mpr
    ((Geo06.ManifoldMapClasses.chart_invariants (smoothAtlas_contDiff_one S) hsingleton j p
      (hjImm p).1 e (euclideanChart q) he rfl hp (hsource (j p))).2.1.mp (hjImm p))

end JointGeometry.Smooth

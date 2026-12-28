import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.WeakWhitney
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.RegularLevels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.ProperEmbedding
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.WeakImmersion
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.ProperWhitney

namespace JointTopology.WeakWhitney
open SmoothManifolds SmoothManifolds.FiniteRegularityData
  SmoothManifolds.RegularLevels Contracts.WeakWhitney
universe u v

/-- Use the global identity target chart for both smoothness and the full
differential, including at boundary points of the source. -/
theorem toSmoothImmersion : toSmoothImmersionType.{u} := by
  intro n q a M _ S T f hT hf
  obtain ⟨d, hd, hsrc, hid⟩ := hT
  have hmem : ∀ x, f x ∈ d.source := fun x => hsrc.symm ▸ Set.mem_univ (f x)
  have heq : (fun y => (d (f y)).val) = f := funext fun y => hid (f y)
  have hs : IsSmooth S T f := by
    intro x
    obtain ⟨e, he, hx⟩ := S.smoothStructure.property.1.1 x
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _ S.smoothStructure.property.1
      T.smoothStructure.property.1 f x).mpr
    refine ⟨(hf.1 x).1, e, he, d, hd, hx, hmem x, ?_⟩
    unfold ChartContDiffAt MapData.ChartContDiffAt
    rw [heq]
    exact (hf.1 x).2 e he hx
  refine ⟨hs, ?_⟩
  intro x
  obtain ⟨e, he, hx⟩ := S.smoothStructure.property.1.1 x
  apply (MapClasses.chart_invariants S T f
    (manifoldContDiff_of_le ⊤ 1 _ _ f (by simp) hs) x e d he hd hx (hmem x)).2.1.mpr
  unfold chartDerivative
  rw [heq]
  exact hf.2 e he x hx

theorem closedRange : closedRangeType.{u,v} := by
  intro m n a b M N _ _ S T f he hp
  have hc := ProperEmbedding.proper_isClosedMap T f (smoothMap_continuous S T f he.1) hp
  simpa only [Set.image_univ] using hc Set.univ isClosed_univ

theorem compactEmbedding : compactEmbeddingType.{u,v} := by
  intro m n a b M N _ _ _ S T f hf hi
  exact ProperEmbedding.compact_injective_immersion S T f hf.1 hi hf.2

theorem existsProperEmbedding : existsProperEmbeddingType.{u} := by
  intro n a M _ S
  obtain ⟨f, hf, hi, hp, hh⟩ := ProperWhitney.exists_proper_embedding S
  let T := standardEuclideanManifold (2*n+1)
  have hT := standardEuclideanManifold_standard (2*n+1)
  have him := toSmoothImmersion S T f hT hf
  have he : IsSmoothEmbedding S T f := ⟨him.1, hi, him.2, hh⟩
  exact ⟨T, hT, f, he, hp, closedRange S T f he hp⟩

theorem existsImmersion : existsImmersionType.{u} := by
  intro n a M _ S
  obtain ⟨f, hf⟩ := WeakImmersion.exists_immersion S
  have hT := standardEuclideanManifold_standard (2*n)
  exact ⟨standardEuclideanManifold (2*n), hT, f, toSmoothImmersion S _ f hT hf⟩

end JointTopology.WeakWhitney

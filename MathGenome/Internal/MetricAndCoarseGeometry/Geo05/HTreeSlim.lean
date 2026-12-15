import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Trees
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlim
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.SegmentLaws

/-! Tripod triangles are zero-slim. -/

open Set unitInterval

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

private theorem side_subset_otherSides_of_isTripod {T : GeodesicTriangle X}
    (h : IsTripod T) (i : Fin 3) : triangleSide T i ⊆ otherTriangleSides T i := by
  obtain ⟨_, leg, _, hside⟩ := h
  have sides (j : Fin 3) :
      triangleSide T j = range (leg j).val ∪ range (leg (j + 1)).val := by
    -- Forget the arclength coordinates in the graph of the side.
    simpa only [HSlimSpec.triangleSide, image_union, ← range_comp'] using
      congrArg (Set.image (Prod.snd : ℝ × X → X)) (hside j).2
  have prev_ne : i + 2 ≠ i := by fin_cases i <;> decide
  have next_ne : i + 1 ≠ i := by fin_cases i <;> decide
  have prev_next : i + 2 + 1 = i := by fin_cases i <;> decide
  intro p hp
  rw [sides i] at hp
  apply mem_iUnion.mpr
  rcases hp with hp | hp
  · refine ⟨⟨i + 2, prev_ne⟩, ?_⟩
    change p ∈ triangleSide T (i + 2)
    rw [sides, prev_next]
    exact Or.inr hp
  · refine ⟨⟨i + 1, next_ne⟩, ?_⟩
    change p ∈ triangleSide T (i + 1)
    rw [sides]
    exact Or.inl hp

/-- Every labelled triangle of a real tree is zero-slim. -/
theorem uniformlySlim_zero_of_isRealTree (h : IsRealTree X) : UniformlySlim X 0 := by
  refine ⟨le_rfl, fun T => ⟨le_rfl, ?_⟩⟩
  intro i p hp
  exact ⟨p, side_subset_otherSides_of_isTripod (h.2.2 T) i hp, (dist_self p).le⟩

/-- A nonempty real tree satisfies MathGenome's zero-slim metric-tree predicate. -/
theorem isMetricTree_of_isRealTree [Nonempty X] (h : IsRealTree X) :
    LinearAlgebraicGroups.Geometry.IsMetricTree X := by
  refine ⟨SegmentLaws.geodesic_iff_isGeodesicSpace.mp h.1, ?_⟩
  intro a b c p q r t
  let qRev := LinearAlgebraicGroups.Geometry.GeodesicSegment.reverse q
  let T : GeodesicTriangle X :=
    ⟨![a, b, c], Fin.cases p (Fin.cases r (Fin.cases qRev (fun i => Fin.elim0 i)))⟩
  have ht : p.val t ∈ otherTriangleSides T 0 :=
    side_subset_otherSides_of_isTripod (h.2.2 T) 0 ⟨t, rfl⟩
  obtain ⟨⟨i, hi⟩, s, hs⟩ := mem_iUnion.mp ht
  fin_cases i
  · exact (hi rfl).elim
  · exact Or.inr ⟨s, hs⟩
  · change qRev.val s = p.val t at hs
    rw [SegmentLaws.reverse_apply] at hs
    exact Or.inl ⟨σ s, hs⟩

end Geo05

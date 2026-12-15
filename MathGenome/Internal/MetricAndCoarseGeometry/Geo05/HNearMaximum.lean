import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlimExtrema
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HNearMaximum

/-! A nearly maximizing triangle for the localization argument of D02.04. -/

namespace Geo05

open Filter Set
open scoped Topology

universe u

variable {X : Type u} [MetricSpace X]

private def transportSegmentEnd {a b c : X} (h : b = c)
    (p : GeodesicSegment a b) : GeodesicSegment a c :=
  h ▸ p

private theorem range_transportSegmentEnd {a b c : X} (h : b = c)
    (p : GeodesicSegment a b) :
    range (fun t => (transportSegmentEnd h p).val t) = range (fun t => p.val t) := by
  subst c
  rfl

private def rotateTriangle (T : GeodesicTriangle X) (i : Fin 3) : GeodesicTriangle X :=
  ⟨fun j => T.v (i + j), fun j =>
    transportSegmentEnd (congrArg T.v (add_assoc i j 1)) (T.side (i + j))⟩

private theorem triangleSide_rotate (T : GeodesicTriangle X) (i j : Fin 3) :
    triangleSide (rotateTriangle T i) j = triangleSide T (i + j) :=
  range_transportSegmentEnd _ _

private theorem otherTriangleSides_rotate (T : GeodesicTriangle X) (i j : Fin 3) :
    otherTriangleSides (rotateTriangle T i) j = otherTriangleSides T (i + j) := by
  ext p
  simp only [otherTriangleSides, HSlimSpec.otherTriangleSides, mem_iUnion, triangleSide_rotate]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨⟨i + k.val, fun h => k.property (add_left_cancel h)⟩, hk⟩
  · rintro ⟨k, hk⟩
    have hindex : i + (k.val - i) = k.val := by rw [add_comm i, sub_add_cancel]
    have hne : k.val - i ≠ j := by
      intro h
      apply k.property
      rw [← hindex, h]
    exact ⟨⟨k.val - i, hne⟩, by simpa only [hindex] using hk⟩

private theorem perimeter_rotate (T : GeodesicTriangle X) (i : Fin 3) :
    (rotateTriangle T i).perimeter = T.perimeter := by
  change (∑ j : Fin 3, dist (T.v (i + j)) (T.v (i + (j + 1)))) =
    ∑ j : Fin 3, dist (T.v j) (T.v (j + 1))
  simp only [← add_assoc]
  exact Equiv.sum_comp (Equiv.addLeft i) (fun j => dist (T.v j) (T.v (j + 1)))

private theorem triangleSlimness_rotate (T : GeodesicTriangle X) (i : Fin 3) :
    triangleSlimness (rotateTriangle T i) = triangleSlimness T := by
  apply congrArg sSup
  ext r
  change (∃ (j : Fin 3) (p : X), p ∈ triangleSide (rotateTriangle T i) j ∧
      r = Metric.infDist p (otherTriangleSides (rotateTriangle T i) j)) ↔
    ∃ (j : Fin 3) (p : X), p ∈ triangleSide T j ∧
      r = Metric.infDist p (otherTriangleSides T j)
  simp only [triangleSide_rotate, otherTriangleSides_rotate]
  exact (Equiv.addLeft i).exists_congr (fun _ => Iff.rfl)

theorem exists_near_maximum_triangle :
    HNearMaximumSpec.exists_near_maximum_triangle := by
  intro X _ _ _hgeo hlimit hunbounded
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((tendsto_order.mp hlimit).2 (1 / 100 : ℝ) (by norm_num))
  obtain ⟨_, ⟨μ, hμ, rfl⟩, hlarge⟩ :=
    not_bddAbove_iff.mp hunbounded (max 1 R + 1)
  have hμpos : 0 < μ :=
    (show (0 : ℝ) < max 1 R + 1 from by
      have := le_max_left (1 : ℝ) R
      linarith).trans (hlarge.trans_le (slimnessFunction_bounds μ hμ).2)
  obtain ⟨T, hperimeter, hnear⟩ :=
    exists_triangleSlimness_gt_sub (X := X) μ 1 hμ zero_lt_one
  have hthreshold : max 1 R ≤ triangleSlimness T := by linarith
  have hone : 1 ≤ triangleSlimness T := (le_max_left _ _).trans hthreshold
  have hlinear (t : ℝ) (ht : triangleSlimness T ≤ t) :
      slimnessFunction X t ≤ (1 / 100 : ℝ) * t := by
    have htpos : 0 < t := zero_lt_one.trans_le (hone.trans ht)
    have hRt : R ≤ t := (le_max_right _ _).trans (hthreshold.trans ht)
    exact ((div_lt_iff₀ htpos).mp (hR t hRt)).le
  obtain ⟨i, x, y, hx, hy, hsup, hdist⟩ := exists_triangleSlimness_eq_dist T
  refine ⟨μ, rotateTriangle T i, triangleSlimness T, x, y, hμpos, ?_, ?_, hone, ?_,
    ?_, ?_, hdist.symm.trans hsup.symm, ?_, hlinear⟩
  · change (rotateTriangle T i).perimeter ≤ μ
    rwa [perimeter_rotate]
  · exact (triangleSlimness_rotate T i).symm
  · linarith
  · simpa only [triangleSide_rotate, add_zero] using hx
  · simpa only [otherTriangleSides_rotate, add_zero] using hy
  · simpa only [otherTriangleSides_rotate, add_zero] using hsup.symm

end Geo05

import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HSlimFunction
import Mathlib.Topology.Order.Compact

/-! Attainment and bounds for the slimness suprema in D02.04. -/

open Set

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

private def triangleDistances (T : GeodesicTriangle X) : Set ℝ :=
  {r | ∃ (i : Fin 3) (p : X), p ∈ triangleSide T i ∧
    r = Metric.infDist p (otherTriangleSides T i)}

private theorem triangleDistances_nonempty (T : GeodesicTriangle X) :
    (triangleDistances T).Nonempty :=
  ⟨_, 0, (T.side 0).val 0, ⟨0, rfl⟩, rfl⟩

private theorem triangleDistances_compact (T : GeodesicTriangle X) :
    IsCompact (triangleDistances T) := by
  have h : triangleDistances T =
      ⋃ i : Fin 3, (fun p => Metric.infDist p (otherTriangleSides T i)) '' triangleSide T i := by
    ext r
    simp only [triangleDistances, mem_ofPred_eq, mem_iUnion, mem_image]
    exact exists_congr (fun _ => exists_congr (fun _ => and_congr_right (fun _ => eq_comm)))
  rw [h]
  exact isCompact_iUnion (fun i =>
    (isCompact_triangleSide T i).image (Metric.continuous_infDist_pt _))

theorem exists_triangleSlimness_eq_dist (T : GeodesicTriangle X) :
    ∃ (i : Fin 3) (p q : X),
      p ∈ triangleSide T i ∧ q ∈ otherTriangleSides T i ∧
        triangleSlimness T = Metric.infDist p (otherTriangleSides T i) ∧
        Metric.infDist p (otherTriangleSides T i) = dist p q := by
  have hm : triangleSlimness T ∈ triangleDistances T :=
    (triangleDistances_compact T).sSup_mem (triangleDistances_nonempty T)
  obtain ⟨i, p, hp, hslim⟩ := hm
  obtain ⟨q, hq, hdist⟩ := (isCompact_otherTriangleSides T i).exists_infDist_eq_dist
    (otherTriangleSides_nonempty T i) p
  exact ⟨i, p, q, hp, hq, hslim, hdist⟩

private theorem triangleSlimness_nonneg (T : GeodesicTriangle X) :
    0 ≤ triangleSlimness T := by
  obtain ⟨i, p, q, _, _, hslim, hdist⟩ := exists_triangleSlimness_eq_dist T
  rw [hslim, hdist]
  exact dist_nonneg

theorem slimTriangle_iff_triangleSlimness_le (T : GeodesicTriangle X) (δ : ℝ) :
    SlimTriangle T δ ↔ triangleSlimness T ≤ δ := by
  rw [slimTriangle_iff_infDist]
  constructor
  · rintro ⟨_, h⟩
    apply csSup_le (triangleDistances_nonempty T)
    rintro _ ⟨i, p, hp, rfl⟩
    exact h i p hp
  · intro h
    refine ⟨(triangleSlimness_nonneg T).trans h, ?_⟩
    intro j y hy
    exact (le_csSup (s := triangleDistances T)
      ⟨T.perimeter, perimeter_mem_upperBounds_triangleSlimness T⟩
      ⟨j, y, hy, rfl⟩).trans h

theorem exists_zero_perimeter_triangle (x : X) :
    ∃ T : GeodesicTriangle X, (∀ i, T.v i = x) ∧ T.perimeter = 0 ∧ triangleSlimness T = 0 := by
  let T : GeodesicTriangle X :=
    ⟨fun _ => x, fun _ => ⟨Path.refl x, by
      intro s t
      change dist x x = dist s t * dist x x
      simp⟩⟩
  have hperimeter : T.perimeter = 0 := by simp [SegmentSpec.GeodesicTriangle.perimeter, T]
  refine ⟨T, fun _ => rfl, hperimeter, le_antisymm ?_ (triangleSlimness_nonneg T)⟩
  exact (csSup_le (triangleDistances_nonempty T)
    (perimeter_mem_upperBounds_triangleSlimness T)).trans hperimeter.le

private def slimnessValues (X : Type u) [MetricSpace X] (t : ℝ) : Set ℝ :=
  {r | ∃ T : GeodesicTriangle X, T.perimeter ≤ t ∧ r = triangleSlimness T}

private theorem slimnessValues_eq_empty (hX : ¬ Nonempty X) (t : ℝ) :
    slimnessValues X t = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro _ ⟨T, _, _⟩
  exact hX ⟨T.v 0⟩

private theorem zero_mem_slimnessValues [Nonempty X] {t : ℝ} (ht : 0 ≤ t) :
    0 ∈ slimnessValues X t := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨T, _, hperimeter, hslim⟩ := exists_zero_perimeter_triangle x
  exact ⟨T, hperimeter.trans_le ht, hslim.symm⟩

theorem slimnessFunction_bounds [Nonempty X] (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ slimnessFunction X t ∧ slimnessFunction X t ≤ t := by
  have hz := zero_mem_slimnessValues (X := X) ht
  have hb := mem_upperBounds_slimnessFunction X t
  exact ⟨le_csSup (s := slimnessValues X t) ⟨t, hb⟩ hz, csSup_le ⟨0, hz⟩ hb⟩

theorem monotoneOn_slimnessFunction : MonotoneOn (slimnessFunction X) (Ici 0) := by
  intro s hs t _ hst
  change sSup (slimnessValues X s) ≤ sSup (slimnessValues X t)
  by_cases hX : Nonempty X
  · refine csSup_le_csSup ⟨t, mem_upperBounds_slimnessFunction X t⟩
      ⟨0, zero_mem_slimnessValues hs⟩ ?_
    rintro _ ⟨T, hT, rfl⟩
    exact ⟨T, hT.trans hst, rfl⟩
  · rw [slimnessValues_eq_empty hX s, slimnessValues_eq_empty hX t]

theorem triangleSlimness_le_slimnessFunction (T : GeodesicTriangle X) (t : ℝ)
    (hT : T.perimeter ≤ t) : triangleSlimness T ≤ slimnessFunction X t :=
  le_csSup (s := slimnessValues X t) ⟨t, mem_upperBounds_slimnessFunction X t⟩ ⟨T, hT, rfl⟩

theorem exists_triangleSlimness_gt_sub [Nonempty X] (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ T : GeodesicTriangle X, T.perimeter ≤ t ∧
      slimnessFunction X t - ε < triangleSlimness T := by
  obtain ⟨_, ⟨T, hT, rfl⟩, hlt⟩ :=
    exists_lt_of_lt_csSup (s := slimnessValues X t)
      ⟨0, zero_mem_slimnessValues ht⟩ (sub_lt_self (slimnessFunction X t) hε)
  exact ⟨T, hT, hlt⟩

theorem hyperbolic_iff_bddAbove_slimnessFunction (hgeo : Geodesic X) :
    Hyperbolic X ↔ BddAbove (slimnessFunction X '' Ici 0) := by
  constructor
  · rintro ⟨_, δ, hδ, h⟩
    refine ⟨δ, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    by_cases hX : Nonempty X
    · apply csSup_le (s := slimnessValues X t) ⟨0, zero_mem_slimnessValues ht⟩
      rintro _ ⟨T, _, rfl⟩
      exact (slimTriangle_iff_triangleSlimness_le T δ).mp (h T)
    · change sSup (slimnessValues X t) ≤ δ
      rwa [slimnessValues_eq_empty hX t, Real.sSup_empty]
  · rintro ⟨C, hC⟩
    refine ⟨hgeo, max C 0, le_max_right _ _, fun T => ?_⟩
    have hp : 0 ≤ T.perimeter := Finset.sum_nonneg (fun _ _ => dist_nonneg)
    apply (slimTriangle_iff_triangleSlimness_le T _).mpr
    exact (triangleSlimness_le_slimnessFunction T _ le_rfl).trans
      ((hC (mem_image_of_mem _ hp)).trans (le_max_left _ _))

end Geo05

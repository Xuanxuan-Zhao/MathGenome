import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GVolumeInterior
import Mathlib.MeasureTheory.Integral.Indicator

open MeasureTheory Metric Filter
open scoped Topology RealInnerProductSpace
universe u
namespace A056.Geometry

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

private theorem eventually_mem_of_interior (K : ConvexBody V) {x : V}
    (hx : x ∈ interior (K : Set V)) : ∀ᶠ L in 𝓝 K, x ∈ L := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [ball_mem_nhds K hr] with L hL
  let P : ConvexBody V := ⟨{x}, convex_singleton x, isCompact_singleton, Set.singleton_nonempty x⟩
  suffices P ≤ L from this (show x ∈ P from Set.mem_singleton x)
  apply (body_le_iff_unit_support P L).mpr
  intro u hu
  obtain ⟨y, hy, he⟩ := (support_max P u).1
  change y ∈ ({x} : Set V) at hy
  rw [Set.mem_singleton_iff] at hy
  subst y
  have hm : x + r • u ∈ K := by
    apply hsub
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, hu, mul_one]
  have hs := inner_le_bodySupport hm u
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hs
  have hd := (abs_le.mp ((dist_le_iff_support L K r hr.le).mp (mem_ball.mp hL).le u hu)).1
  rw [← he]
  linarith

variable [MeasurableSpace V] [BorelSpace V]

theorem continuous_body_volume :
    Continuous (fun K : ConvexBody V => volume (K : Set V)) := by
  rw [continuous_iff_continuousAt]
  intro K
  let B := K + (1 : ℝ) • unitBody V
  refine tendsto_measure_of_ae_tendsto_indicator (𝓝 K) (As := fun L => (L : Set V))
    K.isCompact.measurableSet (fun L => L.isCompact.measurableSet)
    B.isCompact.measurableSet B.isCompact.measure_lt_top.ne ?_ ?_
  · filter_upwards [ball_mem_nhds K zero_lt_one] with L hL
    exact ((dist_le_iff_parallel L K 1 zero_le_one).mp (mem_ball.mp hL).le).1
  · have ha : ∀ᵐ x ∂volume, x ∉ frontier (K : Set V) :=
      ae_iff.mpr (by simpa using volume_frontier_eq_zero _ K.isCompact K.convex)
    filter_upwards [ha] with x hx
    by_cases h : x ∈ (K : Set V)
    · have hi : x ∈ interior (K : Set V) := by
        by_contra hn
        exact hx ⟨subset_closure h, hn⟩
      filter_upwards [eventually_mem_of_interior K hi] with L hm
      exact iff_of_true hm h
    · obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp K.isClosed.isOpen_compl x h
      filter_upwards [ball_mem_nhds K hr] with L hL
      refine iff_of_false (fun hm => ?_) h
      obtain ⟨y, hy, hd⟩ := exists_dist_lt_of_hausdorffDist_lt
        (s := (L : Set V)) (t := (K : Set V)) hm (mem_ball.mp hL) ConvexBody.hausdorffEDist_ne_top
      exact hs (mem_ball.mpr (dist_comm y x ▸ hd)) hy

theorem body_volume_lt (K L : ConvexBody V) (h : K ≤ L)
    (hi : (interior (L : Set V)).Nonempty) (hne : K ≠ L) :
    volume (K : Set V) < volume (L : Set V) :=
  volume_lt_of_ssubset _ K.isCompact K.convex _ L.isCompact L.convex
    ⟨h, fun h' => hne (le_antisymm h h')⟩ hi

end A056.Geometry

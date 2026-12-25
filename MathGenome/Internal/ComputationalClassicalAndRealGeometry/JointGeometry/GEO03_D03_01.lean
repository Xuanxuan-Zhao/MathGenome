import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D03_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_IntersectionChoices
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_RelativeTowers
import Mathlib.Order.Interval.Set.Infinite

namespace JointGeometry.GEO03_D03_01

open D07.Ch15.StraightedgeCompass
open Specs.JointGeometry.GEO03_D03_01
open JointGeometry.IntersectionChoices

universe v

private theorem line_infinite {a b : Point} (hab : a ≠ b) :
    (Curve.line a b).locus.Infinite := by
  let f (t : ℝ) : Point := (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))
  have hf : Function.Injective f := by
    intro t u h
    by_cases hx : b.1 - a.1 = 0
    · have hy : b.2 - a.2 ≠ 0 := by
        intro hy
        exact hab (Prod.ext (sub_eq_zero.mp hx).symm (sub_eq_zero.mp hy).symm)
      have hcoord := congrArg Prod.snd h
      exact mul_right_cancel₀ hy (add_left_cancel hcoord)
    · have hcoord := congrArg Prod.fst h
      exact mul_right_cancel₀ hx (add_left_cancel hcoord)
  apply (Set.infinite_range_of_injective hf).mono
  rintro p ⟨t, rfl⟩
  change (b.1 - a.1) * (a.2 + t * (b.2 - a.2) - a.2) =
    (b.2 - a.2) * (a.1 + t * (b.1 - a.1) - a.1)
  ring

private theorem circle_infinite {c u v : Point} (hr : 0 < squaredDistance u v) :
    (Curve.circle c u v).locus.Infinite := by
  let r := Real.sqrt (squaredDistance u v)
  have hrpos : 0 < r := Real.sqrt_pos.2 hr
  have hrsq : r ^ 2 = squaredDistance u v := Real.sq_sqrt hr.le
  intro hfinite
  apply Set.Ioo_infinite (show c.1 - r < c.1 + r by linarith)
  apply (hfinite.image Prod.fst).subset
  intro x hx
  have hx' : |x - c.1| < r := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hrad : 0 ≤ squaredDistance u v - (x - c.1) ^ 2 := by
    rw [← hrsq]
    exact sub_nonneg.mpr (sq_le_sq.mpr (hx'.le.trans (le_abs_self r)))
  let y := Real.sqrt (squaredDistance u v - (x - c.1) ^ 2)
  refine ⟨(x, c.2 + y), ?_, rfl⟩
  change (x - c.1) ^ 2 + (c.2 + y - c.2) ^ 2 = squaredDistance u v
  rw [add_sub_cancel_left]
  exact add_eq_of_eq_sub' (Real.sq_sqrt hrad)

private theorem mem_available_of_finite_locus {L : IntermediateField ℚ ℝ}
    {S : Set Point} (hS : ∀ p ∈ S, HasCoordinates L p) {k : Curve}
    (hk : k.Available S) (hf : k.locus.Finite) {p : Point} (hp : p ∈ k.locus) :
    p ∈ S := by
  cases k with
  | line a b =>
    exact (line_infinite hk.2.2 hf).elim
  | circle c u v =>
    have hr : squaredDistance u v = 0 := by
      by_contra hn
      have hnonneg : 0 ≤ squaredDistance u v := add_nonneg (sq_nonneg _) (sq_nonneg _)
      exact circle_infinite (lt_of_le_of_ne hnonneg (Ne.symm hn)) hf
    obtain ⟨h, _⟩ := zero_radius L S c u v hS hk hr
    rw [h, Set.mem_singleton_iff] at hp
    exact hp.symm ▸ hk.1

private theorem intersection_rules (L : IntermediateField ℚ ℝ) (S : Set Point)
    (hS : ∀ p ∈ S, HasCoordinates L p) : IntersectionRules L S where
  line_line a b c d := IntersectionChoices.line_line L S a b c d hS
  line_circle a b c u v := IntersectionChoices.line_circle L S a b c u v hS
  distinct_center_circles c u v e w z :=
    IntersectionChoices.distinct_center_circles L S c u v e w z hS
  concentric_circles c u v w z _ _ := IntersectionChoices.concentric_circles c u v w z
  zero_radius c u v hk hr := by
    obtain ⟨hl, hc⟩ := IntersectionChoices.zero_radius L S c u v hS hk hr
    exact ⟨hl, hk.1, hc⟩
  distinct_loci k l := IntersectionChoices.distinct_available_intersections L S k l hS
  finite_choice p hp := by
    constructor
    · rintro ⟨k, l, hk, hl, _, hf, hpl⟩
      exact ⟨k, l, hk, hl, hf, hpl⟩
    · rintro ⟨k, l, hk, hl, hf, hpl⟩
      refine ⟨k, l, hk, hl, ?_, hf, hpl⟩
      intro heq
      rw [← heq, Set.inter_self] at hf
      exact hp (mem_available_of_finite_locus hS hk hf hpl.1)

theorem intersection_rules_and_relative_constructibility :
    IntersectionRulesAndRelativeConstructibility.{v} := by
  intro P
  refine ⟨fun L S _ hS ↦ intersection_rules L S hS, ?_, ?_, ?_, ?_, ?_⟩
  · exact RelativeTowers.obtainable_coordinate_criterion P
  · exact RelativeTowers.point_criterion P
  · intro a b
    rw [RelativeTowers.projection_axis_criterion P a, RelativeTowers.projection_axis_criterion P b]
    exact RelativeTowers.common_tower_criterion P a b
  · exact RelativeTowers.normal_closure_criterion P
  · intro a ha
    exact RelativeTowers.necessary_degree P a ((RelativeTowers.projection_axis_criterion P a).mp ha)

end JointGeometry.GEO03_D03_01

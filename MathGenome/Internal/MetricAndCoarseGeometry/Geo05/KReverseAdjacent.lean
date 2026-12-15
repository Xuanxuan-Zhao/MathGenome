import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KHingeMono
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KModelInterior
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngleTriangle
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KSquare
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KReverseAdjacent

/-! Reverse squared-distance comparison implies the adjacent germ-angle bound. -/

open Filter Set unitInterval
open scoped Topology ENNReal

namespace Geo05.KReverseAdjacent

open KModels
open LinearAlgebraicGroups.Geometry.GeodesicSegment (subpath)
open ReverseAdjacentSpec (AlongOppositeSides)

universe u
variable {X : Type u} [MetricSpace X] {p : X}

theorem lowerSideComparison (h : ReverseSquaredDistanceComparison X) :
    LowerSideComparison 0 X := by
  intro x y z γ _ _ _ t
  have hcn := h z γ t
  change sidePointDistance 0 (dist x y) (dist x z) (dist y z) (t : ℝ) 1 ≤ dist z (γ.val t)
  by_cases hxy : dist x y = 0
  · have hxy' := dist_eq_zero.mp hxy
    subst y
    rw [(SegmentLaws.constant_segments x).2 γ t]
    simp [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, dist_comm x z]
  · by_cases hxz : dist x z = 0
    · have hxz' := dist_eq_zero.mp hxz
      subst z
      simpa [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, hxy]
        using (SegmentLaws.dist_source γ t).ge
    · simp only [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, hxy, hxz,
        ite_false, ite_true]
      apply (Real.sqrt_le_left dist_nonneg).2
      rw [dist_comm x z, dist_comm y z]
      convert hcn using 1
      ring

private theorem admissibleFlat (p x y : X) :
    AdmissibleLengths 0 (dist p x) (dist p y) (dist x y) := by
  apply (admissibleLengths_iff _ _ _ _).2
  refine ⟨dist_nonneg, dist_nonneg, dist_nonneg, ?_, ?_, ?_, ?_⟩
  · simpa only [dist_comm y x] using dist_triangle p y x
  · exact dist_triangle p x y
  · simpa only [dist_comm x p] using dist_triangle x p y
  · change ENNReal.ofReal _ < 2 * Specs.Geo05.KModels.DValue 0
    simp [Specs.Geo05.KModels.DValue]

theorem jointAngle (h : ReverseSquaredDistanceComparison X)
    (a b : GermRepresentative p) {s t : ℝ}
    (hs : s ∈ Ioc 0 a.length) (ht : t ∈ Ioc 0 b.length) :
    let θ := germAngle 0 a.toGerm b.toGerm
    HasHingeAngle 0 a b θ ∧ HasGermAngle 0 a.toGerm b.toGerm θ ∧
      hingeComparisonAngle 0 a b (s, t) ≤ θ := by
  have has := a.dist_point_base ⟨hs.1.le, hs.2⟩
  have hbt := b.dist_point_base ⟨ht.1.le, ht.2⟩
  have hadm := admissibleFlat p (a.point s) (b.point t)
  rw [dist_comm p (a.point s), dist_comm p (b.point t), has, hbt] at hadm
  have hj := HingeMono.jointLimitOn (lowerSideComparison h) a b
    ⟨hs, fun _ _ => mem_univ _⟩ ⟨ht, fun _ _ => mem_univ _⟩
    ⟨hadm, hs.1, ht.1⟩
  exact ⟨hj.1, (hasGermAngle_toGerm_iff 0 a b _).2 hj.1, hj.2.2.2⟩

theorem germAngles (h : ReverseSquaredDistanceComparison X) :
    (∀ g j : GeodesicGerm p, HasGermAngle 0 g j (germAngle 0 g j)) ∧
      (∀ g j k : GeodesicGerm p,
        germAngle 0 g k ≤ germAngle 0 g j + germAngle 0 j k) := by
  have hangle (g j : GeodesicGerm p) : HasGermAngle 0 g j (germAngle 0 g j) := by
    refine Quotient.inductionOn₂ g j (fun a b => ?_)
    exact (jointAngle h a b (s := a.length) (t := b.length)
      ⟨a.length_pos, le_rfl⟩ ⟨b.length_pos, le_rfl⟩).2.1
  exact ⟨hangle, fun g j k => KAngleTriangle.angle_triangle
    (hangle g j) (hangle j k) (hangle g k)⟩

/-- A nonconstant normalized segment gives an arclength representative with the same endpoint. -/
theorem exists_representative {x y : X} (γ : GeodesicSegment x y) (h : 0 < dist x y) :
    ∃ a : GermRepresentative x, a.endpoint = y ∧
      ∀ t : I, a.point ((t : ℝ) * dist x y) = γ.val t := by
  obtain ⟨e, _, he⟩ := SegmentLaws.segment_equiv x y
  let a : GermRepresentative x := ⟨y, h, e.symm γ⟩
  refine ⟨a, rfl, fun t => ?_⟩
  have ht : (t : ℝ) * dist x y ∈ Icc 0 (dist x y) :=
    (SegmentSpec.arcParameter x y t).property
  change (if h' : (t : ℝ) * dist x y ∈ Icc 0 (dist x y)
    then (e.symm γ).val ⟨(t : ℝ) * dist x y, h'⟩ else x) = γ.val t
  rw [dite_eq_left ht]
  exact he γ t

/-- At an interior point of a nonconstant segment, its two subsegments provide
representatives satisfying the common-segment hypothesis of `adjacentAngleSum`. -/
theorem exists_opposite_representatives {x y : X} (γ : GeodesicSegment x y) (m : I)
    (hL : 0 < dist x y) (hm0 : 0 < (m : ℝ)) (hm1 : (m : ℝ) < 1) :
    ∃ a b : GermRepresentative (γ.val m),
      a.endpoint = x ∧ b.endpoint = y ∧ AlongOppositeSides γ m a b := by
  have hl : dist (γ.val m) (γ.val 0) = (m : ℝ) * dist x y := by
    rw [γ.val.source, dist_comm, SegmentLaws.dist_source]
  have hr : dist (γ.val m) (γ.val 1) = (1 - (m : ℝ)) * dist x y := by
    rw [γ.val.target, SegmentLaws.dist_target]
  have hlpos : 0 < dist (γ.val m) (γ.val 0) := by
    rw [hl]
    exact mul_pos hm0 hL
  have hrpos : 0 < dist (γ.val m) (γ.val 1) := by
    rw [hr]
    exact mul_pos (sub_pos.mpr hm1) hL
  obtain ⟨a, ha, hap⟩ := exists_representative (subpath γ m 0) hlpos
  obtain ⟨b, hb, hbp⟩ := exists_representative (subpath γ m 1) hrpos
  refine ⟨a, b, ha.trans γ.val.source, hb.trans γ.val.target,
    min _ _, lt_min hlpos hrpos, fun s hs => ?_⟩
  let u : I := ⟨s / dist (γ.val m) (γ.val 0), div_nonneg hs.1.le hlpos.le,
    (div_le_one hlpos).2 ((le_min_iff.mp hs.2).1)⟩
  let v : I := ⟨s / dist (γ.val m) (γ.val 1), div_nonneg hs.1.le hrpos.le,
    (div_le_one hrpos).2 ((le_min_iff.mp hs.2).2)⟩
  have hu : (u : ℝ) * dist (γ.val m) (γ.val 0) = s := div_mul_cancel₀ _ hlpos.ne'
  have hv : (v : ℝ) * dist (γ.val m) (γ.val 1) = s := div_mul_cancel₀ _ hrpos.ne'
  refine ⟨Icc.convexComb m 0 u, Icc.convexComb m 1 v, ?_, ?_, ?_, ?_⟩
  · rw [← hu, hl, Icc.coe_convexComb]
    change ((m : ℝ) - ((1 - (u : ℝ)) * (m : ℝ) + (u : ℝ) * 0)) * dist x y = _
    ring
  · rw [← hv, hr, Icc.coe_convexComb]
    change ((1 - (v : ℝ)) * (m : ℝ) + (v : ℝ) * 1 - (m : ℝ)) * dist x y = _
    ring
  · change a.point s = _
    rw [← hu, hap, SegmentLaws.subpath_apply]
  · change b.point s = _
    rw [← hv, hbp, SegmentLaws.subpath_apply]

private theorem adjacentComparison {x y : X}
    (h : ReverseSquaredDistanceComparison X)
    (γ : GeodesicSegment x y) (m : I) (a b c : GermRepresentative (γ.val m))
    {s : ℝ} (hs : 0 < s) (hc : s ≤ c.length) (l r : I)
    (hl : ((m : ℝ) - (l : ℝ)) * dist x y = s)
    (hr : ((r : ℝ) - (m : ℝ)) * dist x y = s)
    (ha : a.point s = γ.val l) (hb : b.point s = γ.val r) :
    hingeComparisonAngle 0 a c (s, s) + hingeComparisonAngle 0 b c (s, s) ≤ Real.pi := by
  have hL : 0 < dist x y := by
    have hne : dist x y ≠ 0 := by
      intro hz
      exact hs.ne' ((by simpa [hz] using hl) : 0 = s).symm
    exact lt_of_le_of_ne dist_nonneg hne.symm
  have hlm : (l : ℝ) ≤ m := sub_nonneg.mp
    (nonneg_of_mul_nonneg_left (hl ▸ hs.le) hL)
  have hmr : (m : ℝ) ≤ r := sub_nonneg.mp
    (nonneg_of_mul_nonneg_left (hr ▸ hs.le) hL)
  let half : I := ⟨1 / 2, by norm_num⟩
  have hmid : Icc.convexComb l r half = m := by
    apply Subtype.ext
    rw [Icc.coe_convexComb]
    change (1 - 1 / 2) * (l : ℝ) + (1 / 2) * (r : ℝ) = (m : ℝ)
    have heq : (m : ℝ) - (l : ℝ) = (r : ℝ) - (m : ℝ) :=
      mul_right_cancel₀ hL.ne' (hl.trans hr.symm)
    linarith
  have hleft : dist (γ.val m) (γ.val l) = s := by
    rw [γ.property, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlm), hl]
  have hright : dist (γ.val m) (γ.val r) = s := by
    rw [dist_comm, γ.property, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hmr), hr]
  have hlength : dist (γ.val l) (γ.val r) = s + s := by
    rw [dist_comm, γ.property, Subtype.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (hlm.trans hmr))]
    linarith
  have hcs := c.dist_point_base ⟨hs.le, hc⟩
  rw [dist_comm] at hcs
  have hfull := admissibleFlat (γ.val l) (γ.val r) (c.point s)
  have hal := admissibleFlat (γ.val m) (γ.val l) (c.point s)
  have har := admissibleFlat (γ.val m) (γ.val r) (c.point s)
  rw [hlength] at hfull
  rw [hleft, hcs] at hal
  rw [hright, hcs] at har
  have hside := lowerSideComparison h (γ.val l) (γ.val r) (c.point s) (subpath γ l r)
    (fun _ => mem_univ _) (mem_univ _) (by simp [Specs.Geo05.KModels.DValue]) half
  rw [SegmentLaws.subpath_apply, hmid, dist_comm (c.point s) (γ.val m), hcs, hlength] at hside
  have hfrac : s / (s + s) = (half : ℝ) := by
    change s / (s + s) = 1 / 2
    have hne := (add_pos hs hs).ne'
    field_simp
    ring
  have hmodel : KModelInterior.modelDistance 0 s s
      (dist (γ.val l) (c.point s)) (dist (γ.val r) (c.point s)) ≤ s := by
    change sidePointDistance 0 (s + s) _ _ (s / (s + s)) 1 ≤ s
    rw [hfrac]
    exact hside
  have hang := (KModelInterior.modelDistanceLeIffAngleSumLePi hs hs hfull hs hal har).1 hmodel
  simpa only [hingeComparisonAngle, GermSpec.hingeComparisonAngle, ha, hb] using hang

theorem adjacentAngleSum {x y : X} (h : ReverseSquaredDistanceComparison X)
    (γ : GeodesicSegment x y) (m : I) (a b c : GermRepresentative (γ.val m))
    (hab : AlongOppositeSides γ m a b) :
    germAngle 0 a.toGerm c.toGerm + germAngle 0 b.toGerm c.toGerm ≤ Real.pi := by
  obtain ⟨ε, hε, hloc⟩ := hab
  have hdiag : Tendsto (fun s : ℝ => (s, s)) (𝓝[>] (0 : ℝ)) positiveArclengthPairs := by
    exact tendsto_id.prodMk tendsto_id
  have halim := (jointAngle h a c (s := a.length) (t := c.length)
    ⟨a.length_pos, le_rfl⟩ ⟨c.length_pos, le_rfl⟩).1
  have hblim := (jointAngle h b c (s := b.length) (t := c.length)
    ⟨b.length_pos, le_rfl⟩ ⟨c.length_pos, le_rfl⟩).1
  change Tendsto _ positiveArclengthPairs _ at halim hblim
  apply le_of_tendsto ((halim.comp hdiag).add (hblim.comp hdiag))
  filter_upwards [Ioc_mem_nhdsGT hε, Ioc_mem_nhdsGT c.length_pos] with s hse hsc
  obtain ⟨l, r, hl, hr, ha, hb⟩ := hloc s hse
  exact adjacentComparison h γ m a b c hse.1 hsc.2 l r hl hr ha hb

end Geo05.KReverseAdjacent

import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.DyadicGrids
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.DyadicPaths
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.GeodesicLength
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.LengthMidpoints

/-! Midpoint criteria for complete metric spaces. -/

open Set
open scoped ENNReal NNReal

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X] [CompleteSpace X]

/-- A complete metric space is a length space if and only if every pair admits
a midpoint of every positive error. -/
theorem lengthSpace_iff_hasApproximateMidpoints :
    LengthSpace X ↔ HasApproximateMidpoints X := by
  refine ⟨hasApproximateMidpoints_of_lengthSpace, ?_⟩
  intro hmid x y
  apply le_antisymm
  · by_contra! h
    obtain ⟨L, hL, hdist, hintrinsic⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    have hxy : dist x y < L := by
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at hdist
      exact hdist
    obtain ⟨p, ⟨hzero, hlast, hdouble, hbound⟩, _⟩ :=
      exists_dyadicGrid_of_approximateMidpoints hmid hL hxy
    obtain ⟨γ, hγ, _⟩ := dyadicPathExtension x y L hL p hzero hlast hdouble hbound
    have hcurve : IsCurve γ.extend 0 1 :=
      ⟨zero_le_one, γ.continuous_extend.continuousOn⟩
    have hlip : LipschitzOnWith (⟨L, hL⟩ : ℝ≥0) γ.extend (Icc 0 1) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro s hs t ht
      rw [γ.extend_apply hs, γ.extend_apply ht]
      exact hγ.dist_le_mul ⟨s, hs⟩ ⟨t, ht⟩
    have hlen : curveLength γ.extend 0 1 ≤ ENNReal.ofReal L := by
      rw [ENNReal.ofReal_eq_coe_nnreal hL]
      have hlen := curveLength_le_of_lipschitzOnWith hlip
      rwa [sub_zero, ENNReal.ofReal_one, mul_one] at hlen
    have hle : intrinsicDist x y ≤ curveLength γ.extend 0 1 := by
      simpa only [Path.extend_zero, Path.extend_one] using intrinsicDist_le_curveLength hcurve
    exact (hle.trans hlen).not_gt hintrinsic
  · apply le_sInf
    rintro l ⟨a, b, γ, hγ, hx, hy, rfl⟩
    simpa only [hx, hy] using edist_le_curveLength γ hγ.1

/-- A complete metric space is geodesic if and only if every pair admits
a midpoint of error zero. -/
theorem geodesic_iff_hasExactMidpoints : Geodesic X ↔ HasExactMidpoints X := by
  refine ⟨hasExactMidpoints_of_geodesic, ?_⟩
  intro hmid
  apply SegmentLaws.geodesic_iff_normalized.mpr
  intro x y
  obtain ⟨p, hzero, hlast, hdouble, hbound⟩ :=
    exists_dyadicGrid_of_exactMidpoints hmid (dist_nonneg (x := x) (y := y)) le_rfl
  obtain ⟨γ, hγ, _⟩ :=
    dyadicPathExtension x y (dist x y) dist_nonneg p hzero hlast hdouble hbound
  exact ⟨⟨γ, SegmentLaws.isGeodesicSegment_of_lipschitz γ hγ rfl⟩⟩

end Geo05

import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Intrinsic
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ArcLength

open Set
open scoped ENNReal

namespace Geo05

universe u

/-- In a length space, every point in the closed `R`-ball is within distance
`R + η - r` of some point in the closed `r`-ball, for positive `η`. -/
theorem exists_dist_le_of_lengthSpace {X : Type u} [MetricSpace X]
    (hX : LengthSpace X) {o x : X} {r R η : ℝ}
    (hr : 0 ≤ r) (hrR : r ≤ R) (hx : dist o x ≤ R) (hη : 0 < η) :
    ∃ z : X, dist o z ≤ r ∧ dist z x ≤ R + η - r := by
  have hR : 0 ≤ R := hr.trans hrR
  have hbound : intrinsicDist o x < ENNReal.ofReal (R + η) := by
    rw [hX o x, edist_dist, ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hR hη)]
    exact hx.trans_lt (lt_add_of_pos_right R hη)
  obtain ⟨a, b, γ, hγ, ha, hb, hshort⟩ := exists_curveLength_lt_of_intrinsicDist_lt hbound
  have hfin : Rectifiable γ a b := hshort.trans ENNReal.ofReal_lt_top
  let L := arcLengthParam γ a b
  have hL₀ : 0 ≤ L := ENNReal.toReal_nonneg
  have hL : L < R + η := by
    rw [← ofReal_arcLengthParam hfin (right_mem_Icc.mpr hγ.1),
      ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hR hη)] at hshort
    exact hshort
  obtain ⟨f, hfactor, hlip, _⟩ := exists_arclength_reparametrization hγ hfin
  have hf₀ : f 0 = o := by
    have h := hfactor (left_mem_Icc.mpr hγ.1)
    change γ a = f (arcLengthParam γ a a) at h
    simpa only [ha, arcLengthParam, curveLength_self, ENNReal.toReal_zero] using h.symm
  have hfL : f L = x := (hfactor (right_mem_Icc.mpr hγ.1)).symm.trans hb
  have hdist {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
      dist (f s) (f t) ≤ dist s t := by
    simpa only [NNReal.coe_one, one_mul] using hlip.dist_le_mul s hs t ht
  have hfrom₀ {t : ℝ} (ht : t ∈ Icc 0 L) : dist o (f t) ≤ t := by
    simpa only [hf₀, dist_comm (0 : ℝ) t, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      using hdist (left_mem_Icc.mpr hL₀) ht
  by_cases hLr : L ≤ r
  · exact ⟨x, hfL ▸ (hfrom₀ (right_mem_Icc.mpr hL₀)).trans hLr, by
      rw [dist_self]
      exact sub_nonneg.mpr (hrR.trans (le_of_lt (lt_add_of_pos_right R hη)))⟩
  · have hrL : r ≤ L := (lt_of_not_ge hLr).le
    have hrmem : r ∈ Icc 0 L := ⟨hr, hrL⟩
    refine ⟨f r, hfrom₀ hrmem, ?_⟩
    have hrest := hdist hrmem (right_mem_Icc.mpr hL₀)
    rw [hfL, dist_comm r L, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrL)] at hrest
    exact hrest.trans (sub_le_sub_right hL.le r)

end Geo05

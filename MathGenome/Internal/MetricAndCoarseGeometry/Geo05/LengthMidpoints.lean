import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Intrinsic
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ArcLength
import Mathlib.Tactic.Linarith

/-! Approximate midpoints in length spaces, from C01.02. -/

open Set

namespace Geo05

universe u

/-- Bisecting the arclength of a sufficiently short curve gives an approximate midpoint. -/
theorem hasApproximateMidpoints_of_lengthSpace {X : Type u} [MetricSpace X]
    (hX : LengthSpace X) : HasApproximateMidpoints X := by
  intro x y ε hε
  have hbound : 0 < dist x y + 2 * ε := by linarith [dist_nonneg (x := x) (y := y)]
  have hshort : intrinsicDist x y < ENNReal.ofReal (dist x y + 2 * ε) := by
    rw [hX x y, edist_dist, ENNReal.ofReal_lt_ofReal_iff hbound]
    linarith
  obtain ⟨a, b, γ, hγ, hx, hy, hlength⟩ :=
    exists_curveLength_lt_of_intrinsicDist_lt hshort
  have hfin : Rectifiable γ a b := hlength.trans_le le_top
  let L := arcLengthParam γ a b
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  have hLlt : L < dist x y + 2 * ε := by
    have h := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.ofReal_ne_top).2 hlength
    rwa [ENNReal.toReal_ofReal hbound.le] at h
  obtain ⟨η, hfactor, hlip, _⟩ := exists_arclength_reparametrization hγ hfin
  have hstart : η 0 = x := by
    simpa [Function.comp_apply, arcLengthParam, hx] using
      (hfactor (left_mem_Icc.mpr hγ.1)).symm
  have hend : η L = y := by
    simpa only [Function.comp_apply, hy, L] using
      (hfactor (right_mem_Icc.mpr hγ.1)).symm
  have hzero : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL⟩
  have hmid : L / 2 ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have hlast : L ∈ Icc 0 L := ⟨hL, le_rfl⟩
  have hleft := hlip.dist_le_mul 0 hzero (L / 2) hmid
  have hright := hlip.dist_le_mul (L / 2) hmid L hlast
  rw [hstart, NNReal.coe_one, one_mul, Real.dist_eq, zero_sub, abs_neg,
    abs_of_nonneg hmid.1] at hleft
  rw [hend, NNReal.coe_one, one_mul, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr hmid.2), neg_sub] at hright
  exact ⟨η (L / 2), hε.le, by linarith, by linarith⟩

end Geo05

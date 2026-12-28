import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Normed

namespace FourVolumeAnalysis.AN02

/-- Invert a linear map whose normalization differs from the identity by less
than one, measuring the inverse on each vector in the normalized target norm. -/
theorem normalizedLinear
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X ≃L[ℝ] Y) (T : X →L[ℝ] Y) {q : ℝ}
    (h : ‖ContinuousLinearMap.id ℝ X - A.symm.toContinuousLinearMap.comp T‖ ≤ q)
    (hq : q < 1) :
    ∃ e : X ≃L[ℝ] Y, e.toContinuousLinearMap = T ∧
      ∀ v : Y, ‖e.symm v‖ ≤ ‖A.symm v‖ / (1 - q) := by
  let S := A.symm.toContinuousLinearMap.comp T
  have hu : IsUnit S := by
    have h' : ‖(1 : X →L[ℝ] X) - S‖ < 1 := h.trans_lt hq
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one h'
  let e := (ContinuousLinearEquiv.ofUnit hu.unit).trans A
  have he : e.toContinuousLinearMap = T := by
    ext x
    exact A.apply_symm_apply (T x)
  refine ⟨e, he, fun v => ?_⟩
  have lower (x : X) : ‖x‖ * (1 - q) ≤ ‖A.symm (T x)‖ := by
    have herr : ‖x - A.symm (T x)‖ ≤ q * ‖x‖ :=
      ((ContinuousLinearMap.id ℝ X - S).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right h (norm_nonneg x))
    rw [mul_sub, mul_one, mul_comm ‖x‖ q]
    exact sub_le_comm.mp ((norm_sub_norm_le x (A.symm (T x))).trans herr)
  apply (le_div_iff₀ (sub_pos.mpr hq)).2
  have hv : T (e.symm v) = v := by
    rw [← he]
    exact e.apply_symm_apply v
  simpa only [hv] using lower (e.symm v)

end FourVolumeAnalysis.AN02

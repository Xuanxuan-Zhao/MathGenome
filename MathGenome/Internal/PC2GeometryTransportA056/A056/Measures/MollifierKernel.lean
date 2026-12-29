import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.MollifierKernel
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.EuclideanData
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace A056

namespace MollifierKernel
abbrev mollifierBump := A056.mollifierBump
abbrev mollifier := A056.mollifier
abbrev scaledMollifier := A056.scaledMollifier
end MollifierKernel

variable {d : ℕ}

private lemma bump_smooth : ContDiff ℝ ∞ (mollifierBump d) := by
  have he : mollifierBump d = fun x : E d => expNegInvGlue (1 - ‖x‖ ^ 2) := by
    funext x
    by_cases h : ‖x‖ < 1
    · have hp : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      simp [mollifierBump, h, expNegInvGlue, not_le.mpr hp, div_eq_mul_inv]
    · have hn : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith [le_of_not_gt h]
      simp [mollifierBump, h, expNegInvGlue.zero_of_nonpos hn]
  rw [he]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

private lemma bump_nonneg (x : E d) : 0 ≤ mollifierBump d x := by
  unfold mollifierBump
  split
  · exact (Real.exp_pos _).le
  · exact le_rfl

private lemma bump_pos_iff (x : E d) : 0 < mollifierBump d x ↔ ‖x‖ < 1 := by
  by_cases h : ‖x‖ < 1 <;> simp [mollifierBump, h, Real.exp_pos]

private lemma kernel_support {t : ℝ} (ht : 0 < t) {f : E d → ℝ}
    (hn : ∀ x, 0 ≤ f x) (hp : ∀ x, 0 < f x ↔ ‖x‖ < t) :
    tsupport f = Metric.closedBall 0 t ∧ HasCompactSupport f := by
  have hs : Function.support f = Metric.ball 0 t := by
    ext x
    rw [Function.mem_support, ← (hn x).lt_iff_ne', hp, Metric.mem_ball, dist_zero_right]
  have he : tsupport f = Metric.closedBall 0 t := by
    rw [tsupport, hs, closure_ball _ ht.ne']
  exact ⟨he, show IsCompact (tsupport f) from he.symm ▸ isCompact_closedBall _ _⟩

theorem mollifierBump_integral_pos (d : ℕ) :
    0 < ∫ x, mollifierBump d x ∂euclideanVolume d := by
  apply bump_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (kernel_support one_pos bump_nonneg bump_pos_iff).2 bump_nonneg (x := 0)
  exact ((bump_pos_iff _).2 (by simp)).ne'

theorem mollifier_integral (d : ℕ) : (∫ x, mollifier d x ∂euclideanVolume d) = 1 := by
  unfold mollifier
  rw [integral_const_mul, inv_mul_cancel₀ (mollifierBump_integral_pos d).ne']

theorem scaledMollifier_properties (d : ℕ) (t : ℝ) (ht : 0 < t) :
    MollifierKernelSpec.properties (scaledMollifier d t) t := by
  have hm : ContDiff ℝ ∞ (mollifier d) := contDiff_const.mul bump_smooth
  have hs : ContDiff ℝ ∞ (scaledMollifier d t) :=
    contDiff_const.mul (hm.comp ((contDiff_id : ContDiff ℝ ∞ (fun x : E d => x)).const_smul t⁻¹))
  have ha := inv_pos.mpr (pow_pos ht d)
  have hb := inv_pos.mpr (mollifierBump_integral_pos d)
  have hn : ∀ x, 0 ≤ scaledMollifier d t x :=
    fun x => mul_nonneg ha.le (mul_nonneg hb.le (bump_nonneg _))
  have hp : ∀ x, 0 < scaledMollifier d t x ↔ ‖x‖ < t := by
    intro x
    rw [scaledMollifier, mollifier, mul_pos_iff_of_pos_left ha, mul_pos_iff_of_pos_left hb,
      bump_pos_iff, norm_smul_of_nonneg (inv_nonneg.mpr ht.le), ← div_eq_inv_mul,
      div_lt_one ht]
  obtain ⟨he, hc⟩ := kernel_support ht hn hp
  refine ⟨hs, ?_, hn, fun x => (hp x).2, he, hc,
    hs.continuous.integrable_of_hasCompactSupport hc, ?_⟩
  · intro x
    simp only [scaledMollifier, mollifier, mollifierBump, smul_neg, norm_neg]
  · unfold scaledMollifier
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg _ _ ht.le,
      mollifier_integral, smul_eq_mul, mul_one]
    simp [E, finrank_euclideanSpace, ht.ne']

theorem mollifier_properties (d : ℕ) :
    MollifierKernelSpec.properties (mollifier d) 1 := by
  have he : scaledMollifier d 1 = mollifier d := by
    funext x
    simp [scaledMollifier]
  rw [← he]
  exact scaledMollifier_properties d 1 one_pos

@[simp] theorem mollifier_dim_zero (x : E 0) : mollifier 0 x = 1 := by
  have h := mollifier_integral 0
  rw [euclideanVolume_zero, integral_dirac] at h
  exact (Subsingleton.elim x (0 : E 0)).symm ▸ h

@[simp] theorem scaledMollifier_dim_zero (t : ℝ) (x : E 0) :
    scaledMollifier 0 t x = 1 := by simp [scaledMollifier]

end A056

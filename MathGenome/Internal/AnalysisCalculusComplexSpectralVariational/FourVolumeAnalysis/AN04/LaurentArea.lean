import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.LaurentArea
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Complex MeasureTheory
open scoped ComplexConjugate Real
noncomputable section
namespace FourVolumeAnalysis.AN04.LaurentArea

private def mode (k : ℤ) (t : ℝ) := exp (k * (t * I))

private lemma mc (k : ℤ) : Continuous (mode k) := by unfold mode; fun_prop

private lemma md (k : ℤ) (t : ℝ) :
    HasDerivAt (mode k) (k * I * mode k t) t := by
  unfold mode
  convert (((hasDerivAt_id' t).ofReal_comp.mul_const I).const_mul (k : ℂ)).cexp using 1
  push_cast
  ring

private lemma ends (k : ℤ) : mode k (2 * π) = mode k 0 := by
  simp [mode, exp_int_mul_two_pi_mul_I]

private lemma mn (k : ℤ) (t : ℝ) : ‖mode k t‖ = 1 := by
  simp [mode, exp_int_mul, norm_zpow]

private lemma mconj (k : ℤ) (t : ℝ) : conj (mode k t) = mode (-k) t := by
  simp [mode, ← exp_conj]

private lemma parts (k : ℤ) {w v : ℝ → ℂ} (hw : Continuous w) (hv : Continuous v)
    (hd : ∀ t, HasDerivAt w (v t) t) (he : w (2 * π) = w 0) :
    (∫ t in (0:ℝ)..2*π, mode k t * v t) =
      -(k * I) * (∫ t in (0:ℝ)..2*π, mode k t * w t) := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u' := fun t => k * I * mode k t) (mc k).continuousOn hw.continuousOn
    (fun t _ => md k t) (fun t _ => hd t)
    ((continuous_const.mul (mc k)).intervalIntegrable _ _) (hv.intervalIntegrable _ _),
    ends, he, sub_self, zero_sub, neg_mul, ← intervalIntegral.integral_const_mul]
  simp only [mul_assoc]

private lemma orth (j k : ℤ) :
    (∫ t in (0:ℝ)..2*π, mode j t * mode (-k) t) =
      if j = k then (2 * π : ℂ) else 0 := by
  split
  · subst j
    simp [mode, ← exp_add, intervalIntegral.integral_const, Complex.real_smul]
  · rename_i h
    have e := parts j (mc (-k)) (continuous_const.mul (mc (-k))) (md (-k)) (ends (-k))
    simp only [Pi.mul_apply, Int.cast_neg] at e
    simp_rw [mul_left_comm (mode j _) _ (mode (-k) _)] at e
    rw [intervalIntegral.integral_const_mul] at e
    apply (mul_eq_zero.mp (show ((j:ℂ) - k) * I *
      (∫ t in (0:ℝ)..2*π, mode j t * mode (-k) t) = 0 by linear_combination e)).resolve_left
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) I_ne_zero

/- At t = 0 the modes are one, so absolute summability there gives a majorant
   for termwise integration against any continuous function. -/
private lemma pair {c : ℕ → ℂ} {k : ℕ → ℤ} {w : ℝ → ℂ}
    (hs : ∀ t, HasSum (fun n => c n * mode (k n) t) (w t))
    {f : ℝ → ℂ} (hf : Continuous f) :
    HasSum (fun n => c n * ∫ t in (0:ℝ)..2*π, mode (k n) t * f t)
      (∫ t in (0:ℝ)..2*π, w t * f t) := by
  have hc : Summable (fun n => ‖c n‖) := by
    simpa only [norm_mul, mn, mul_one] using (hs 0).summable.norm
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n t => ‖c n‖ * ‖f t‖)
    (fun n => (continuous_const.mul ((mc _).mul hf)).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun t _ => by simp [mn])
    (Filter.Eventually.of_forall fun t _ => hc.mul_right _) ?_
    (Filter.Eventually.of_forall fun t _ => ((hs t).mul_right _).congr_fun fun n => by ring)
  simp_rw [tsum_mul_right]
  exact (continuous_const.mul hf.norm).intervalIntegrable _ _

/- Extract the coefficients of w by orthogonality. Integration by parts
   transfers the derivative from w to each conjugate mode. -/
private lemma areaSum {c : ℕ → ℂ} {k : ℕ → ℤ} {w : ℝ → ℂ}
    (hk : Function.Injective k)
    (hs : ∀ t, HasSum (fun n => c n * mode (k n) t) (w t))
    (hw : ContDiff ℝ 1 w) (he : w (2 * π) = w 0) :
    HasSum (fun n => (k n : ℂ) * (‖c n‖ : ℂ)^2)
      ((2 * I * π)⁻¹ * ∫ t in (0:ℝ)..2*π, conj (w t) * deriv w t) := by
  have coeff (n : ℕ) :
      (∫ t in (0:ℝ)..2*π, mode (-k n) t * w t) = c n * (2 * π : ℂ) := by
    simp_rw [mul_comm (mode (-k n) _) (w _)]
    apply (pair hs (mc (-k n))).unique
    apply (hasSum_ite_eq n (c n * (2 * π : ℂ))).congr_fun
    intro m
    simp only [orth, hk.eq_iff]
    split <;> simp_all
  have hsc (t : ℝ) : HasSum (fun n => conj (c n) * mode (-k n) t) (conj (w t)) := by
    simp_rw [← mconj, ← map_mul]
    exact Complex.hasSum_conj.mpr (by simp only [starRingEnd_apply, star_star]; exact hs t)
  have hd := hw.continuous_deriv le_rfl
  apply ((pair (k := fun n => -k n) hsc hd).mul_left ((2 * I * π)⁻¹)).congr_fun
  intro n
  rw [parts _ hw.continuous hd (fun t => (hw.differentiable one_ne_zero t).hasDerivAt) he,
    coeff, ← Complex.conj_mul']
  push_cast
  field_simp

private def freq : ℕ → ℤ
  | 0 => 1
  | n+1 => -(n : ℤ)

private lemma freq_inj : Function.Injective freq := by
  intro m n
  cases m <;> cases n <;> simp [freq] <;> omega

theorem laurentArea : Specs.FourVolumeAnalysis.AN04.LaurentArea.laurentArea_type := by
  intro g b hg hb r hr w a
  have hr0 : 0 < r := by linarith
  have hmem (t : ℝ) : 1 < ‖circleMap 0 r t‖ := by
    rwa [norm_circleMap_zero, abs_of_pos hr0]
  have hw : ContDiff ℝ 1 w := by
    have ho : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
    rw [contDiff_iff_contDiffAt]
    intro t
    exact (((hg.contDiffOn (n := 1) ho).contDiffAt (ho.mem_nhds (hmem t))).restrict_scalars ℝ).comp t
      (contDiff_circleMap 0 r).contDiffAt
  have he : w (2 * π) = w 0 := by
    have h := periodic_circleMap 0 r 0
    rw [zero_add] at h
    exact congrArg g h
  let c : ℕ → ℂ := fun m => Nat.casesOn (motive := fun _ => ℂ) m (r : ℂ) (fun n => b n / (r : ℂ)^n)
  have hs (t : ℝ) : HasSum (fun n => c n * mode (freq n) t) (w t) := by
    apply (hasSum_nat_add_iff' 1).mp
    have h0 : c 0 * mode (freq 0) t = circleMap 0 r t := by
      simp [c, freq, mode, circleMap]
    rw [Finset.sum_range_one, h0]
    apply (hb _ (hmem t)).congr_fun
    intro n
    change b n / (r : ℂ)^n * mode (-(n : ℤ)) t = _
    simp only [mode, Int.cast_neg, Int.cast_natCast, neg_mul, exp_neg, exp_nat_mul]
    simp [circleMap, mul_pow, div_eq_mul_inv, mul_assoc, mul_comm]
  let A := ∫ t in (0:ℝ)..2*π, conj (w t) * deriv w t
  have h := (hasSum_nat_add_iff' 1).mpr (areaSum freq_inj hs hw he)
  have h0 : (freq 0 : ℂ) * (‖c 0‖ : ℂ)^2 = (r : ℂ)^2 := by
    simp [freq, c, abs_of_pos hr0]
  rw [Finset.sum_range_one, h0] at h
  have ha : HasSum (fun n => (a n : ℂ)) (-((2 * I * π)⁻¹ * A - (r : ℂ)^2)) := by
    apply h.neg.congr_fun
    intro n
    change (a n : ℂ) = -(((-(n : ℤ) : ℤ) : ℂ) * (‖b n / (r : ℂ)^n‖ : ℂ)^2)
    simp [a, norm_pow, abs_of_pos hr0, div_pow, ← pow_mul, Nat.mul_comm, mul_div_assoc]
  have sa := Complex.summable_ofReal.mp ha.summable
  refine ⟨sa, ?_⟩
  push_cast
  rw [ha.tsum_eq]
  change (2 * I)⁻¹ * A = _
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

end FourVolumeAnalysis.AN04.LaurentArea

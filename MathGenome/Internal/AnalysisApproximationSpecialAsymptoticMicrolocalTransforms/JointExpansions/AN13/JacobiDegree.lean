import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.JacobiParts
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.JacobiDegree

noncomputable section
open Polynomial MeasureTheory Set Filter
namespace JointExpansions.AN13

abbrev jacobiMeasure := Specs.JointExpansions.AN13.jacobiMeasure

lemma jacobiWeight_pos (α β x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < jacobiWeight α β x := by
  rw [jacobiWeight, Specs.JointExpansions.AN13.jacobiWeight, ite_eq_left (show -1 < x ∧ x < 1 from hx)]
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
    (Real.rpow_pos_of_pos (by linarith [hx.1] : 0 < 1 + x) _)

lemma jacobiWeight_nonneg (α β x : ℝ) : 0 ≤ jacobiWeight α β x := by
  by_cases hx : -1 < x ∧ x < 1
  · exact (jacobiWeight_pos α β x hx).le
  · simp [jacobiWeight, Specs.JointExpansions.AN13.jacobiWeight, hx]

lemma jacobiWeight_intervalIntegrable (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    IntervalIntegrable (jacobiWeight α β) volume (-1) 1 := by
  simpa [jacobiRodriguesInput, Specs.JointExpansions.AN13.jacobiRodriguesInput] using
    jacobiDerivIntegrable α β 0 ha hb 0 le_rfl

lemma jacobiWeight_integrable (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    Integrable (jacobiWeight α β) := by
  have h := (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1:ℝ) ≤ 1)).mp
    (jacobiWeight_intervalIntegrable α β ha hb)
  have e : (Ioo (-1:ℝ) 1).indicator (jacobiWeight α β) = jacobiWeight α β := by
    ext x
    simp only [Set.indicator, mem_Ioo, jacobiWeight, Specs.JointExpansions.AN13.jacobiWeight]
    split <;> rfl
  exact e ▸ h.integrable_indicator measurableSet_Ioo

theorem jacobiFinite (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    IsFiniteMeasure (jacobiMeasure α β) :=
  isFiniteMeasure_withDensity_ofReal (jacobiWeight_integrable α β ha hb).hasFiniteIntegral

theorem jacobiInfiniteSupport (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    (jacobiMeasure α β).support.Infinite := by
  apply (Set.Ioo_infinite (by norm_num : (-1:ℝ) < 1)).mono
  intro x hx
  rw [Measure.mem_support_iff_forall]
  intro U hU
  apply pos_of_ne_zero
  have hm := (jacobiWeight_integrable α β ha hb).aemeasurable.ennreal_ofReal
  apply mt (withDensity_apply_eq_zero' (s := U) hm).mp
  apply ne_of_gt
  apply Measure.measure_pos_of_mem_nhds
  exact inter_mem (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx)
    fun y hy => (ENNReal.ofReal_pos.mpr (jacobiWeight_pos α β y hy)).ne') hU

theorem jacobiOrthogonal (α β : ℝ) (n : ℕ) (ha : -1 < α) (hb : -1 < β)
    (q : ℝ[X]) (hq : q.degree < n) :
    (∫ x in (-1 : ℝ)..1, q.eval x * (jacobi α β n).eval x * jacobiWeight α β x) = 0 := by
  rw [jacobiParts α β n ha hb q, iterate_derivative_eq_zero_of_degree_lt hq]
  simp

lemma jacobiMoment_pos (α β : ℝ) (n : ℕ) (ha : -1 < α) (hb : -1 < β) :
    0 < ∫ x in (-1 : ℝ)..1, (X ^ n : ℝ[X]).eval x * (jacobi α β n).eval x *
      jacobiWeight α β x := by
  have hd : derivative^[n] ((X : ℝ[X]) ^ n) = n.factorial := by
    simpa using iterate_derivative_X_sub_pow_self n (0 : ℝ)
  have hi : IntervalIntegrable (jacobiRodriguesInput α β n) volume (-1) 1 := by
    simpa using jacobiDerivIntegrable α β n ha hb 0 (Nat.zero_le n)
  rw [jacobiParts α β n ha hb, hd]
  simp only [eval_natCast, intervalIntegral.integral_const_mul]
  have hp := intervalIntegral.intervalIntegral_pos_of_pos_on hi
    (fun x hx => jacobiWeight_pos _ _ x hx) (by norm_num)
  exact mul_pos (by positivity) (mul_pos (by positivity) hp)

theorem jacobiDegree (α β : ℝ) (n : ℕ) (ha : -1 < α) (hb : -1 < β) :
    (jacobi α β n).degree = n := by
  refine (degree_le_of_natDegree_le (jacobiDegreeLe α β n)).eq_or_lt.resolve_right ?_
  intro hlt
  let p := jacobi α β n
  have hc : Continuous (fun x => p.eval x) :=
    continuous_iff_continuousAt.mpr fun x => (p.hasDerivAt x).continuousAt
  have hi := (jacobiWeight_intervalIntegrable α β ha hb).continuousOn_mul
    (hc.mul hc).continuousOn
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have hz := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hab
    (ae_of_all _ fun x => mul_nonneg (mul_self_nonneg (p.eval x))
      (jacobiWeight_nonneg α β x)) hi).mp (jacobiOrthogonal α β n ha hb p hlt)
  apply (jacobiMoment_pos α β n ha hb).ne'
  rw [intervalIntegral.integral_of_le hab]
  apply integral_eq_zero_of_ae
  filter_upwards [hz] with x hx
  change p.eval x * p.eval x * jacobiWeight α β x = 0 at hx
  change (X ^ n : ℝ[X]).eval x * p.eval x * jacobiWeight α β x = 0
  rcases mul_eq_zero.mp hx with h | h
  · rw [mul_self_eq_zero.mp h, mul_zero, zero_mul]
  · rw [h, mul_zero]

end JointExpansions.AN13

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C02_KUMMER_WATSON
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ComplexLaplaceMoment
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.KummerRemainder
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_REFLECTION

open Set MeasureTheory Complex
noncomputable section
namespace JointExpansions.AN14

private lemma expansion (a b z : ℂ) (N : ℕ) (ha : 0 < a.re) (hz : 0 < z.re)
    (hi : IntegrableOn (kummerError a b z N) (Ioi 0)) :
    tricomiU a b z =
      z ^ (-a) * (∑ n ∈ Finset.range N, (-1 : ℂ)^n * rising a n * rising (1+a-b) n /
        ((n.factorial : ℂ) * z^n)) +
      (Gamma a)⁻¹ * ∫ t in Ioi (0 : ℝ), kummerError a b z N t := by
  let c (n : ℕ) := (-1 : ℂ)^n * rising (1+a-b) n / (n.factorial : ℂ)
  let f (n : ℕ) (t : ℝ) := c n * (exp (-(z * t)) * (t : ℂ) ^ (a + n - 1))
  have hf (n : ℕ) (_ : n ∈ Finset.range N) :
      Integrable (f n) (volume.restrict (Ioi 0)) :=
    (complexLaplaceMoment z a hz ha n).1.integrable.const_mul (c n)
  have he : tricomiKernel a b z =ᵐ[volume.restrict (Ioi 0)]
      fun t => (∑ n ∈ Finset.range N, f n t) + kummerError a b z N t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (mem_Ioi.mp ht))
    unfold tricomiKernel kummerError
    rw [neg_mul, mul_sub, ← add_sub_assoc, eq_sub_iff_add_eq, add_comm]
    congr 1
    unfold kummerPolynomial
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold f c
    rw [show a + n - 1 = a - 1 + n by ring, cpow_add _ _ ht', cpow_natCast]
    ring
  have hz' : z ≠ 0 := fun h => by simp [h] at hz
  have ha' : ∀ k : ℕ, a ≠ -k := by
    intro k h
    rw [h, neg_re, natCast_re] at ha
    exact (not_lt_of_ge (Nat.cast_nonneg k)) (neg_pos.mp ha)
  unfold tricomiU
  rw [integral_congr_ae he, integral_add (integrable_finsetSum _ hf) hi,
    integral_finsetSum _ hf, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold f c rising
  rw [integral_const_mul, (complexLaplaceMoment z a hz ha n).2,
    ← Gamma_add_nat_div_Gamma_eq a ha', cpow_sub _ _ hz', cpow_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem kummerWatson : Specs.kummerWatson := by
  intro K hk ha N hN δ hd hd'
  obtain ⟨C,hC,hrem⟩ := kummerRemainder K hk ha N hN δ hd hd'
  let F (p : ℂ × ℂ) := Real.exp (Real.pi * |p.1.im|) * ‖(Gamma p.1)⁻¹‖
  have hF : Continuous F := by
    exact Continuous.mul (by fun_prop)
      (Gamma_reciprocal.2.1.continuous.comp continuous_fst).norm
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨(|B|+1)*C, by positivity, ?_⟩
  intro a b hab z hz hs
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one hz
  have hne := norm_pos_iff.mp hzpos
  have hr : 0 < z.re :=
    (abs_arg_lt_pi_div_two_iff.mp (hs.trans_lt (sub_lt_self _ hd))).resolve_right hne
  obtain ⟨hi,he⟩ := hrem a b hab z hz hs
  let I := ∫ t in Ioi (0 : ℝ), kummerError a b z N t
  refine ⟨z ^ a * ((Gamma a)⁻¹ * I), ?_, ?_⟩
  · have hI : ‖I‖ ≤ C * ‖z‖ ^ (-a.re - (N : ℝ)) :=
      (norm_integral_le_integral_norm _).trans he
    have harg : -(z.arg * a.im) ≤ Real.pi * |a.im| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_arg_le_pi z) (abs_nonneg _)
    have hbound : Real.exp (-(z.arg * a.im)) * ‖(Gamma a)⁻¹‖ ≤ |B|+1 := by
      calc
        _ ≤ F (a,b) := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) (norm_nonneg _)
        _ ≤ ‖F (a,b)‖ := le_abs_self _
        _ ≤ B := hB _ hab
        _ ≤ |B|+1 := by linarith [le_abs_self B]
    rw [norm_mul, norm_mul, norm_cpow_of_ne_zero hne, div_eq_mul_inv, ← Real.exp_neg]
    calc
      _ = ‖z‖ ^ a.re * (Real.exp (-(z.arg * a.im)) * ‖(Gamma a)⁻¹‖) * ‖I‖ := by ring
      _ ≤ ‖z‖ ^ a.re * (|B|+1) * (C * ‖z‖ ^ (-a.re - (N : ℝ))) := by
        gcongr
      _ = (|B|+1)*C * ‖z‖ ^ (-(N : ℝ)) := by
        rw [show -a.re - (N : ℝ) = -a.re + -(N : ℝ) by ring,
          Real.rpow_add hzpos, Real.rpow_neg hzpos.le]
        have hp := Real.rpow_pos_of_pos hzpos a.re
        field_simp
  · rw [expansion a b z N (ha _ hab) hr hi, mul_add (z ^ (-a)), cpow_neg,
      inv_mul_cancel_left₀ (cpow_ne_zero_iff.mpr (Or.inl hne))]

end JointExpansions.AN14

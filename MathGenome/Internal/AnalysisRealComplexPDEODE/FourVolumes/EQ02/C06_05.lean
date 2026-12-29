import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Factor
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C06_05

open Set MeasureTheory Filter
namespace FourVolumes.EQ02

private theorem primitiveBound {s T t A : ℝ} {b c f : ℝ → ℝ}
    (ht : t ∈ Icc s T) (hb : IntegrableOn b (Icc s T))
    (hc : IntegrableOn c (Icc s T)) (hf : IntervalIntegrable f volume s T)
    (h : ∀ᵐ r ∂volume.restrict (Icc s T),
      f r ≤ b r * (A + ∫ x in s..r, f x) + c r) :
    A + (∫ x in s..t, f x) ≤ A * Real.exp (∫ x in s..t, b x) +
      ∫ r in s..t, Real.exp (∫ x in r..t, b x) * c r := by
  let v := fun r => A + ∫ x in s..r, f x
  have vs : v s = A := by simp [v]
  obtain ⟨hv, dv⟩ := ACVector.ac_of_primitive (x := v) hf (by
    intro r _
    rw [vs])
  rw [uIcc_of_le (ht.1.trans ht.2)] at dv
  rw [mul_comm A]
  have H := Factor.forward hv hb hc (by
    filter_upwards [dv, h] with r dr hr
    rw [dr.deriv]
    exact hr) t ht
  rwa [vs] at H

theorem movingAllowance : Specs.FourVolumes.EQ02.movingAllowanceType := by
  intro s T u a b hu ha hb hn h t ht
  have hst := ht.1.trans ht.2
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hb
  have hbu := hi.mul_continuousOn (g := u) (by rwa [uIcc_of_le hst])
  have hba := hi.mul_continuousOn (g := a) (by rwa [uIcc_of_le hst])
  refine ⟨?_, ?_, ?_⟩
  · have H := primitiveBound (A := 0) ht hb
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hst).mp hba) hbu (by
        filter_upwards [hn, ae_restrict_mem measurableSet_Icc] with r hr hr'
        simp only [zero_add, ← mul_add, add_comm (∫ x in s..r, b x * u x)]
        exact mul_le_mul_of_nonneg_left (h r hr') hr)
    simp only [zero_add, zero_mul] at H
    exact (h t ht).trans (add_le_add_right H _)
  · intro hm
    have sub := Icc_subset_Icc (le_refl s) ht.2
    have H := primitiveBound (A := a t) (t := t) ⟨ht.1, le_rfl⟩ (hb.mono_set sub)
      (c := fun _ => 0) (by simp)
      (hbu.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hst]; exact sub)) (by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset sub hn,
          ae_restrict_mem measurableSet_Icc] with r hr hr'
        rw [add_zero]
        exact mul_le_mul_of_nonneg_left ((h r (sub hr')).trans
          (add_le_add_left (hm (sub hr') ht hr'.2) _)) hr)
    exact (h t ht).trans (by simpa using H)
  · intro A c hc he
    have ci := (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr hc
    have split (r : ℝ) (hr : r ∈ Icc s T) :
        A + (∫ x in s..r, c x + b x * u x) =
          a r + ∫ x in s..r, b x * u x := by
      have sub : uIcc s r ⊆ uIcc s T := by
        rw [uIcc_of_le hr.1, uIcc_of_le hst]
        exact Icc_subset_Icc le_rfl hr.2
      simp only [intervalIntegral.integral_add (ci.mono_set sub)
        (hbu.mono_set sub), he r hr, add_assoc]
    have H := primitiveBound (A := A) ht hb hc (ci.add hbu) (by
      filter_upwards [hn, ae_restrict_mem measurableSet_Icc] with r hr hr'
      rw [split r hr', add_comm (c r)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left (h r hr') hr) _)
    rw [split t ht] at H
    exact (h t ht).trans H

-- The constant equilibrium -d/L gives one direction, and negating d gives the other.
theorem constantSource : Specs.FourVolumes.EQ02.constantSourceType := by
  intro s t L c hst _
  split
  · next hz =>
      subst L
      simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  · next hn =>
      have lower (d : ℝ) :
          d * (Real.exp (L * (t - s)) - 1) / L ≤
            ∫ r in s..t, Real.exp (∫ _x in r..t, L) * d := by
        have H := primitiveBound (s := s) (T := t) (t := t) (A := -(d / L))
          (b := fun _ => L) (c := fun _ => d) (f := fun _ => 0)
          ⟨hst, le_rfl⟩ (continuousOn_const.integrableOn_Icc)
          (continuousOn_const.integrableOn_Icc) intervalIntegrable_const (by
            filter_upwards with r
            simp [mul_neg, mul_div_cancel₀ _ hn])
        have e : (∫ _x in s..t, L) = L * (t - s) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        simp only [intervalIntegral.integral_zero, add_zero, e] at H
        rw [show d * (Real.exp (L * (t - s)) - 1) / L =
            -(d / L) - -(d / L) * Real.exp (L * (t - s)) by ring]
        exact sub_le_iff_le_add'.mpr H
      have H := lower (-c)
      simp only [mul_neg, intervalIntegral.integral_neg, neg_mul, neg_div,
        neg_le_neg_iff] at H
      exact le_antisymm H (lower c)

end FourVolumes.EQ02

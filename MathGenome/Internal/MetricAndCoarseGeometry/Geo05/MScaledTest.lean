import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MCoefficients
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MScaledTest
import Mathlib.MeasureTheory.Function.JacobianOneDim

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace Geo05.MScaledTest

open Geo05.MDistortion
open Geo05.MCoefficients (w_continuous w_pos)

/-- The time-dependent test for comparing an inner radial interval to an outer annulus. -/
def h (K N r R t v : ℝ) : ℝ :=
  if t ∈ Ioo (0 : ℝ) 1 ∧ v ∈ Ioo 0 r ∧ v / t ∈ Ioo r R then
    (v / t ^ 2) * w K N (v / t)
  else 0

theorem h_measurable (K N r R : ℝ) (hN : 1 < N) :
    Measurable (fun p : ℝ × ℝ => h K N r R p.1 p.2) := by
  have hdiv : Measurable (fun p : ℝ × ℝ => p.2 / p.1) :=
    measurable_snd.div measurable_fst
  have hs : MeasurableSet {p : ℝ × ℝ |
      p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo 0 r ∧ p.2 / p.1 ∈ Ioo r R} :=
    (measurable_fst measurableSet_Ioo).inter
      ((measurable_snd measurableSet_Ioo).inter (hdiv measurableSet_Ioo))
  exact Measurable.ite hs ((measurable_snd.div (measurable_fst.pow_const 2)).mul
    ((w_continuous K N hN).measurable.comp hdiv)) measurable_const

theorem h_nonneg (K N r R : ℝ) (hr : 0 < r) (_hrR : r < R)
    (hD : ENNReal.ofReal R < D K N) (t v : ℝ) : 0 ≤ h K N r R t v := by
  unfold h
  split_ifs with hs
  · exact mul_nonneg (div_nonneg hs.2.1.1.le (sq_nonneg t))
      (w_pos K N (v / t) (hr.trans hs.2.2.1)
        ((ENNReal.ofReal_le_ofReal hs.2.2.2.le).trans_lt hD)).le
  · exact le_rfl

private theorem lintegral_w_Ioo {K N a b : ℝ} (hN : 1 < N) (ha : 0 ≤ a) (hab : a ≤ b)
    (hD : ENNReal.ofReal b < D K N) :
    (∫⁻ u in Ioo a b, ENNReal.ofReal (w K N u)) =
      ENNReal.ofReal (∫ u in a..b, w K N u) := by
  have hi := (w_continuous K N hN).intervalIntegrable (μ := volume) a b
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo a b)] w K N :=
    (ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
      (w_pos K N u (ha.trans_lt hu.1) ((ENNReal.ofReal_le_ofReal hu.2.le).trans_lt hD)).le
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab).mp hi) hnn,
    intervalIntegral.integral_of_le hab, restrict_Ioo_eq_restrict_Ioc]

private theorem reciprocal_mem_Ioo {v t r R : ℝ} (ht : 0 < t) (hr : 0 < r) (hR : 0 < R) :
    v / t ∈ Ioo r R ↔ t ∈ Ioo (v / R) (v / r) := by
  change r < v / t ∧ v / t < R ↔ v / R < t ∧ t < v / r
  rw [lt_div_iff₀ ht, div_lt_iff₀ ht, div_lt_iff₀ hR, lt_div_iff₀ hr,
    mul_comm r t, mul_comm R t, and_comm]

theorem lintegral_h (K N r R : ℝ) (hN : 1 < N) (hr : 0 < r) (hrR : r < R)
    (hD : ENNReal.ofReal R < D K N) (v : ℝ) :
    (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (h K N r R t v)) =
      if v ∈ Ioo 0 r then ENNReal.ofReal (V K N R - V K N r) else 0 := by
  by_cases hv : v ∈ Ioo 0 r
  · rw [ite_eq_left hv]
    let A := Ioo (v / R) (v / r)
    have hR := hr.trans hrR
    have htpos {t : ℝ} (ht : t ∈ A) : 0 < t := (div_pos hv.1 hR).trans ht.1
    have hAt {t : ℝ} (ht : t ∈ A) : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨htpos ht, ht.2.trans ((div_lt_one hr).2 hv.2)⟩
    have hsupp : Function.support (fun t => ENNReal.ofReal (h K N r R t v)) ⊆ A := by
      intro t ht
      unfold Function.support at ht
      simp only [mem_ofPred_eq, h] at ht
      split_ifs at ht with hs
      · exact (reciprocal_mem_Ioo hs.1.1 hr hR).mp hs.2.2
      · exact (ht ENNReal.ofReal_zero).elim
    have himage : (fun t => v / t) '' A = Ioo r R := by
      ext u
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact (reciprocal_mem_Ioo (htpos ht) hr hR).mpr ht
      · intro hu
        have hu0 : 0 < u := hr.trans hu.1
        have htu := div_pos hv.1 hu0
        have heq : v / (v / u) = u := by field_simp [hv.1.ne', hu0.ne']
        exact ⟨v / u, (reciprocal_mem_Ioo htu hr hR).mp (heq.symm ▸ hu), heq⟩
    have hderiv (t : ℝ) (ht : t ∈ A) :
        HasDerivWithinAt (fun x => v / x) (-v / t ^ 2) A t := by
      simpa using ((hasDerivAt_const t v).fun_div (hasDerivAt_id' t) (htpos ht).ne').hasDerivWithinAt
    have hinj : InjOn (fun t => v / t) A := by
      apply StrictAntiOn.injOn
      intro x hx y hy hxy
      exact (div_lt_div_iff_of_pos_left hv.1 (htpos hy) (htpos hx)).2 hxy
    calc
      (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (h K N r R t v)) =
          ∫⁻ t in A, ENNReal.ofReal (h K N r R t v) := by
        rw [setLIntegral_eq_of_support_subset (hsupp.trans (fun _ ht => hAt ht)),
          setLIntegral_eq_of_support_subset hsupp]
      _ = ∫⁻ t in A, ENNReal.ofReal (|-v / t ^ 2|) * ENNReal.ofReal (w K N (v / t)) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro t ht
        have hvt := (reciprocal_mem_Ioo (htpos ht) hr hR).mpr ht
        have hquot : 0 ≤ v / t ^ 2 := div_nonneg hv.1.le (sq_nonneg t)
        change ENNReal.ofReal (h K N r R t v) =
          ENNReal.ofReal (|-v / t ^ 2|) * ENNReal.ofReal (w K N (v / t))
        rw [h, ite_eq_left ⟨hAt ht, hv, hvt⟩, neg_div, abs_neg, abs_of_nonneg hquot,
          ENNReal.ofReal_mul hquot]
      _ = ∫⁻ u in Ioo r R, ENNReal.ofReal (w K N u) := by
        have hchange := lintegral_image_eq_lintegral_abs_deriv_mul
          measurableSet_Ioo hderiv hinj (fun z => ENNReal.ofReal (w K N z))
        rw [himage] at hchange
        exact hchange.symm
      _ = ENNReal.ofReal (V K N R - V K N r) := by
        rw [lintegral_w_Ioo hN hr.le hrR.le hD]
        congr 1
        have hc := w_continuous K N hN
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hc.intervalIntegrable (μ := volume) 0 r) (hc.intervalIntegrable r R)
        change V K N r + (∫ u in r..R, w K N u) = V K N R at hadd
        linarith
  · simp [h, hv]

theorem lintegral_h_scaled (K N r R : ℝ) (hN : 1 < N) (hr : 0 < r) (hrR : r < R)
    (hD : ENNReal.ofReal R < D K N) (u : ℝ) (hu : 0 < u) (huD : ENNReal.ofReal u < D K N) :
    (∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (h K N r R t (t * u)) *
      ENNReal.ofReal (t * w K N (t * u) / w K N u)) =
      if u ∈ Ioo r R then ENNReal.ofReal (V K N r) else 0 := by
  have hcancel {t : ℝ} (ht : 0 < t) : t * u / t = u := by
    rw [mul_comm t u, mul_div_cancel_right₀ _ ht.ne']
  by_cases huA : u ∈ Ioo r R
  · rw [ite_eq_left huA]
    let A := Ioo (0 : ℝ) (r / u)
    let f := fun t => ENNReal.ofReal (h K N r R t (t * u)) *
      ENNReal.ofReal (t * w K N (t * u) / w K N u)
    have hAt {t : ℝ} (ht : t ∈ A) : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨ht.1, ht.2.trans ((div_lt_one hu).2 huA.1)⟩
    have hsupp : Function.support f ⊆ A := by
      intro t ht
      by_contra hta
      apply ht
      have hout : ¬ (t ∈ Ioo (0 : ℝ) 1 ∧ t * u ∈ Ioo 0 r ∧ t * u / t ∈ Ioo r R) :=
        fun hs => hta ⟨hs.1.1, (lt_div_iff₀ hu).2 hs.2.1.2⟩
      dsimp only [f]
      rw [h, ite_eq_right hout, ENNReal.ofReal_zero, zero_mul]
    have himage : (fun t => t * u) '' A = Ioo 0 r := by
      rw [show (fun t => t * u) = (fun t => u * t) from funext (fun t => mul_comm t u)]
      dsimp only [A]
      rw [image_mul_left_Ioo hu, mul_zero, mul_div_cancel₀ _ hu.ne']
    have hderiv (t : ℝ) (_ht : t ∈ A) :
        HasDerivWithinAt (fun x => x * u) u A t :=
      (hasDerivAt_mul_const u).hasDerivWithinAt
    have hinj : InjOn (fun t => t * u) A := by
      apply StrictMonoOn.injOn
      intro x hx y hy hxy
      exact mul_lt_mul_of_pos_right hxy hu
    change (∫⁻ t in Ioo (0 : ℝ) 1, f t) = _
    calc
      (∫⁻ t in Ioo (0 : ℝ) 1, f t) = ∫⁻ t in A, f t := by
        rw [setLIntegral_eq_of_support_subset (hsupp.trans (fun _ ht => hAt ht)),
          setLIntegral_eq_of_support_subset hsupp]
      _ = ∫⁻ t in A, ENNReal.ofReal (|u|) * ENNReal.ofReal (w K N (t * u)) := by
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro t ht
        have ht0 : 0 < t := ht.1
        have htu : t * u ∈ Ioo 0 r := ⟨mul_pos ht0 hu, (lt_div_iff₀ hu).1 ht.2⟩
        have hw := w_pos K N u hu huD
        dsimp [f]
        rw [h, hcancel ht0, ite_eq_left ⟨hAt ht, htu, huA⟩, abs_of_pos hu,
          ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg htu.1.le (sq_nonneg t)) hw.le),
          ← ENNReal.ofReal_mul hu.le]
        congr 1
        field_simp [ht0.ne', hw.ne']
      _ = ∫⁻ v in Ioo 0 r, ENNReal.ofReal (w K N v) := by
        have hchange := lintegral_image_eq_lintegral_abs_deriv_mul
          measurableSet_Ioo hderiv hinj (fun z => ENNReal.ofReal (w K N z))
        rw [himage] at hchange
        exact hchange.symm
      _ = ENNReal.ofReal (V K N r) :=
        lintegral_w_Ioo hN le_rfl hr.le
          ((ENNReal.ofReal_le_ofReal hrR.le).trans_lt hD)
  · rw [ite_eq_right huA]
    apply setLIntegral_eq_zero measurableSet_Ioo
    intro t ht
    simp [h, hcancel ht.1, huA]

end Geo05.MScaledTest

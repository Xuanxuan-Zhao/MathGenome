import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.NonstationaryBound
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Set intervalIntegral
open scoped Interval

namespace AN06.Oscillation

open NonstationaryBound

private theorem norm_le_intervalSupNorm {u : ℝ → ℂ} {a b t : ℝ}
    (hu : ContinuousOn u (Icc a b)) (ht : t ∈ Icc a b) :
    ‖u t‖ ≤ intervalSupNorm u a b :=
  hu.norm.le_sSup_image_Icc ht

private theorem intervalSupNorm_nonneg {u : ℝ → ℂ} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) (hab : a ≤ b) :
    0 ≤ intervalSupNorm u a b :=
  (norm_nonneg (u a)).trans (norm_le_intervalSupNorm hu (left_mem_Icc.mpr hab))

private theorem abs_inv_le_of_le_abs {μ x : ℝ} (hμ : 0 < μ) (hx : μ ≤ |x|) :
    |x⁻¹| ≤ μ⁻¹ := by
  rw [abs_inv]
  exact inv_le_inv₀ (hμ.trans_le hx) hμ |>.2 hx

private theorem abs_neg_div_sq (x y : ℝ) : |-x / y ^ 2| = |x| / |y| ^ 2 := by
  rw [abs_div, abs_neg, abs_pow]

theorem nonstationary_bound : Specs.AN06.Oscillation.nonstationary_bound_type := by
  intro a b φ u μ freq hab hφ hu hμ hgrad hfreq
  have hU := intervalSupNorm_nonneg hu.continuousOn hab
  rcases hab.eq_or_lt with rfl | hab'
  · simp only [integral_same, norm_zero]
    unfold bound
    simp only [integral_same, add_zero, mul_zero]
    exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
      (div_nonneg (mul_nonneg (by norm_num) hU) hμ.le)
  let s := Icc a b
  let g := derivWithin φ s
  let dg := derivWithin g s
  let du := derivWithin u s
  let r : ℝ → ℝ := fun t => (g t)⁻¹
  let dr : ℝ → ℝ := fun t => -dg t / g t ^ 2
  let c : ℂ := Complex.I * (freq : ℂ)
  let e : ℝ → ℂ := fun t => Complex.exp (c * (φ t : ℂ))
  let de : ℝ → ℂ := fun t => e t * (c * (g t : ℂ))
  let v : ℝ → ℂ := fun t => u t * (r t : ℂ)
  let dv : ℝ → ℂ := fun t => du t * (r t : ℂ) + u t * (dr t : ℂ)
  let U := intervalSupNorm u a b
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hab'
  have hg : ContDiffOn ℝ 1 g s := hφ.derivWithin hs (by norm_num)
  have hcg : ContinuousOn g s := hg.continuousOn
  have hcdg : ContinuousOn dg s := hg.continuousOn_derivWithin hs le_rfl
  have hcdu : ContinuousOn du s := hu.continuousOn_derivWithin hs le_rfl
  have hgnz (t : ℝ) (ht : t ∈ s) : g t ≠ 0 :=
    abs_pos.mp (hμ.trans_le (hgrad hab' t ht))
  have hcr : ContinuousOn r s := hcg.inv₀ hgnz
  have hcdr : ContinuousOn dr s := hcdg.neg.div (hcg.pow 2)
    (fun t ht => pow_ne_zero _ (hgnz t ht))
  have hder (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt r (dr t) s t :=
    ((hg.differentiableOn (by norm_num) t ht).hasDerivWithinAt).inv (hgnz t ht)
  have he (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt e (de t) s t := by
    have h := (hφ.differentiableOn (by norm_num) t ht).hasDerivWithinAt
    exact (h.ofReal_comp.const_mul c).cexp
  have hv (t : ℝ) (ht : t ∈ s) : HasDerivWithinAt v (dv t) s t :=
    ((hu.differentiableOn (by norm_num) t ht).hasDerivWithinAt).mul (hder t ht).ofReal_comp
  have hce : ContinuousOn e s := fun t ht => (he t ht).continuousWithinAt
  have hcde : ContinuousOn de s :=
    hce.mul (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hcg))
  have hcdv : ContinuousOn dv s :=
    (hcdu.mul (Complex.continuous_ofReal.comp_continuousOn hcr)).add
      (hu.continuousOn.mul (Complex.continuous_ofReal.comp_continuousOn hcdr))
  have he_norm (t : ℝ) : ‖e t‖ = 1 := by
    simpa only [e, c, mul_assoc, Complex.ofReal_mul] using
      Complex.norm_exp_I_mul_ofReal (freq * φ t)
  have hv_norm (t : ℝ) (ht : t ∈ s) : ‖v t * e t‖ ≤ U / μ := by
    rw [norm_mul, he_norm, mul_one, show v t = u t * (r t : ℂ) from rfl,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv]
    exact mul_le_mul (norm_le_intervalSupNorm hu.continuousOn ht)
      (abs_inv_le_of_le_abs hμ (hgrad hab' t ht)) (abs_nonneg _) hU
  have hderiv_norm (t : ℝ) (ht : t ∈ s) :
      ‖dv t * e t‖ ≤ μ⁻¹ * ‖du t‖ + U * (|dg t| / |g t| ^ 2) := by
    rw [norm_mul, he_norm, mul_one]
    change ‖du t * (r t : ℂ) + u t * (dr t : ℂ)‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm μ⁻¹]
      exact mul_le_mul_of_nonneg_left (abs_inv_le_of_le_abs hμ (hgrad hab' t ht)) (norm_nonneg _)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show |dr t| = _ from abs_neg_div_sq _ _]
      exact mul_le_mul_of_nonneg_right (norm_le_intervalSupNorm hu.continuousOn ht)
        (div_nonneg (abs_nonneg _) (sq_nonneg _))
  have hIbP : (∫ t in a..b, v t * de t) =
      v b * e b - v a * e a - (∫ t in a..b, dv t * e t) := by
    apply integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    · simpa only [uIcc_of_le hab] using hv
    · simpa only [uIcc_of_le hab] using he
    · exact hcdv.intervalIntegrable_of_Icc hab
    · exact hcde.intervalIntegrable_of_Icc hab
  have hcancel : (∫ t in a..b, v t * de t) = c * (∫ t in a..b, e t * u t) := by
    rw [← integral_const_mul]
    apply integral_congr
    rw [uIcc_of_le hab]
    intro t ht
    have hmul : (r t : ℂ) * (g t : ℂ) = 1 := by
      exact_mod_cast inv_mul_cancel₀ (hgnz t ht)
    change (u t * (r t : ℂ)) * (e t * (c * (g t : ℂ))) = c * (e t * u t)
    calc
      _ = c * (e t * u t) * ((r t : ℂ) * (g t : ℂ)) := by ring
      _ = _ := by rw [hmul, mul_one]
  have hcmajor : ContinuousOn (fun t => μ⁻¹ * ‖du t‖ + U * (|dg t| / |g t| ^ 2)) s :=
    (continuousOn_const.mul hcdu.norm).add
      (continuousOn_const.mul (hcdg.abs.div (hcg.abs.pow 2)
        (fun t ht => pow_ne_zero _ (abs_ne_zero.mpr (hgnz t ht)))))
  have hint :
      ‖∫ t in a..b, dv t * e t‖ ≤
        μ⁻¹ * (∫ t in a..b, ‖du t‖) + U * (∫ t in a..b, |dg t| / |g t| ^ 2) := by
    refine (norm_integral_le_integral_norm hab).trans ?_
    refine (integral_mono_on hab ((hcdv.mul hce).norm.intervalIntegrable_of_Icc hab)
      (hcmajor.intervalIntegrable_of_Icc hab) hderiv_norm).trans_eq ?_
    rw [integral_add, integral_const_mul, integral_const_mul]
    · exact (continuousOn_const.mul hcdu.norm).intervalIntegrable_of_Icc hab
    · exact (continuousOn_const.mul (hcdg.abs.div (hcg.abs.pow 2)
        (fun t ht => pow_ne_zero _ (abs_ne_zero.mpr (hgnz t ht))))).intervalIntegrable_of_Icc hab
  have hscaled : |freq| * ‖∫ t in a..b, e t * u t‖ ≤
      (2 * U + (∫ t in a..b, ‖du t‖)) / μ + U * (∫ t in a..b, |dg t| / |g t| ^ 2) := by
    calc
      _ = ‖c * (∫ t in a..b, e t * u t)‖ := by
        simp [c, Complex.norm_real, Real.norm_eq_abs]
      _ = ‖v b * e b - v a * e a - ∫ t in a..b, dv t * e t‖ := by rw [← hcancel, hIbP]
      _ ≤ ‖v b * e b‖ + ‖v a * e a‖ + ‖∫ t in a..b, dv t * e t‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ U / μ + U / μ +
          (μ⁻¹ * (∫ t in a..b, ‖du t‖) + U * (∫ t in a..b, |dg t| / |g t| ^ 2)) :=
        add_le_add (add_le_add (hv_norm b (right_mem_Icc.mpr hab))
          (hv_norm a (left_mem_Icc.mpr hab))) hint
      _ = _ := by ring
  simpa only [bound, inv_mul_eq_div] using (le_div_iff₀' (abs_pos.mpr hfreq)).2 hscaled

/-- The reciprocal of a monotone nonvanishing function on an interval has
total variation bounded by the reciprocal of its minimum modulus. -/
private theorem integral_abs_reciprocal_deriv_le {a b μ : ℝ} {g : ℝ → ℝ}
    (hab : a < b) (hg : ContDiffOn ℝ 1 g (Icc a b)) (hμ : 0 < μ)
    (hgrad : ∀ t ∈ Icc a b, μ ≤ |g t|)
    (hmono : MonotoneOn g (Icc a b) ∨ AntitoneOn g (Icc a b)) :
    (∫ t in a..b, |derivWithin g (Icc a b) t| / |g t| ^ 2) ≤ μ⁻¹ := by
  let r : ℝ → ℝ := fun t => (g t)⁻¹
  let dg := derivWithin g (Icc a b)
  let dr : ℝ → ℝ := fun t => -dg t / g t ^ 2
  have hgnz (t : ℝ) (ht : t ∈ Icc a b) : g t ≠ 0 :=
    abs_pos.mp (hμ.trans_le (hgrad t ht))
  have hcr : ContinuousOn r (Icc a b) := hg.continuousOn.inv₀ hgnz
  have hcdr : ContinuousOn dr (Icc a b) :=
    (hg.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).neg.div
      (hg.continuousOn.pow 2) (fun t ht => pow_ne_zero _ (hgnz t ht))
  have hFTC : (∫ t in a..b, dr t) = r b - r a := by
    refine integral_eq_sub_of_hasDerivAt_of_le hab.le hcr (fun t ht => ?_)
      (hcdr.intervalIntegrable_of_Icc hab.le)
    have hgt := (hg.differentiableOn (by norm_num) t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    exact (hgt.inv (hgnz t (Ioo_subset_Icc_self ht))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hnozero : (0 : ℝ) ∉ [[r a, r b]] := by
    intro hz
    have hcr' : ContinuousOn r [[a, b]] := by simpa only [uIcc_of_le hab.le] using hcr
    obtain ⟨t, ht, hz'⟩ := intermediate_value_uIcc hcr' hz
    rw [uIcc_of_le hab.le] at ht
    exact inv_ne_zero (hgnz t ht) hz'
  have hdist : |r b - r a| ≤ μ⁻¹ := by
    have ha := abs_le.mp (abs_inv_le_of_le_abs hμ (hgrad a (left_mem_Icc.mpr hab.le)))
    have hb := abs_le.mp (abs_inv_le_of_le_abs hμ (hgrad b (right_mem_Icc.mpr hab.le)))
    change -(μ⁻¹) ≤ r a ∧ r a ≤ μ⁻¹ at ha
    change -(μ⁻¹) ≤ r b ∧ r b ≤ μ⁻¹ at hb
    by_cases hsa : 0 ≤ r a
    · have hsb : 0 ≤ r b := le_of_not_gt fun h => hnozero (mem_uIcc_of_ge h.le hsa)
      exact abs_le.mpr ⟨by linarith [ha.2], by linarith [hb.2]⟩
    · have hsa' : r a ≤ 0 := (lt_of_not_ge hsa).le
      have hsb : r b ≤ 0 := le_of_not_gt fun h => hnozero (mem_uIcc_of_le hsa' h.le)
      exact abs_le.mpr ⟨by linarith [hb.1], by linarith [ha.1]⟩
  simp_rw [← abs_neg_div_sq]
  change (∫ t in a..b, |dr t|) ≤ μ⁻¹
  rcases hmono with hinc | hdec
  · have hh : (∫ t in a..b, |dr t|) = ∫ t in a..b, -dr t := by
      apply integral_congr
      intro t _
      exact abs_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hinc.derivWithin_nonneg) (sq_nonneg _))
    rw [hh, integral_neg, hFTC]
    exact (neg_le_abs _).trans hdist
  · have hh : (∫ t in a..b, |dr t|) = ∫ t in a..b, dr t := by
      apply integral_congr
      intro t _
      exact abs_of_nonneg
        (div_nonneg (neg_nonneg.mpr hdec.derivWithin_nonpos) (sq_nonneg _))
    rw [hh, hFTC]
    exact (le_abs_self _).trans hdist

theorem nonstationary_bound_le_of_monotone :
    Specs.AN06.Oscillation.nonstationary_bound_le_of_monotone_type := by
  intro a b φ u μ freq hab hφ hu hμ hgrad hfreq hmono
  have hU := intervalSupNorm_nonneg hu.continuousOn hab
  have hvar : (∫ t in a..b, |derivWithin (derivWithin φ (Icc a b)) (Icc a b) t| /
      |derivWithin φ (Icc a b) t| ^ 2) ≤ μ⁻¹ := by
    rcases hab.eq_or_lt with rfl | hab'
    · rw [integral_same]
      exact inv_nonneg.mpr hμ.le
    · exact integral_abs_reciprocal_deriv_le hab'
        (hφ.derivWithin (uniqueDiffOn_Icc hab') (by norm_num))
        hμ (hgrad hab') hmono
  unfold bound
  refine (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left hvar hU) _) (inv_nonneg.mpr (abs_nonneg _))).trans_eq ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

theorem nonstationary_bound_of_monotone :
    Specs.AN06.Oscillation.nonstationary_bound_of_monotone_type := by
  intro a b φ u μ freq hab hφ hu hμ hgrad hfreq hmono
  exact (nonstationary_bound a b φ u μ freq hab hφ hu hμ hgrad hfreq).trans
    (nonstationary_bound_le_of_monotone a b φ u μ freq hab hφ hu hμ hgrad hfreq hmono)

end AN06.Oscillation

import MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.DaubechiesScaling
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Plancherel
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.DaubechiesOrthonormal
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Logic.Equiv.Fin.Basic

/-! The scaling filter identities and orthonormality of the Daubechies translates. -/

open MeasureTheory Set Filter
open scoped ComplexConjugate ComplexInnerProductSpace FourierTransform Topology

namespace AN06.Wavelets.Daubechies

noncomputable section

open Specs.AN06.Wavelets.Daubechies
  (phase a b lowPassFactor averagingFactor filterNormSqType filterComplementType
    periodizationPropertiesType translateInnerType translatesOrthonormalType)

open private phase_add phase_norm phase_int phase_zero phase_continuous transform_shift
  transform_eq_integral transform_continuous integrable_of_support from MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.DaubechiesScaling

abbrev periodization := Specs.AN06.Wavelets.Daubechies.periodization
abbrev integerTranslate := Specs.AN06.Wavelets.Daubechies.integerTranslate

private theorem phase_re (t : ℝ) : (phase t).re = Real.cos (2 * (Real.pi * t)) := by
  unfold phase
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((-(2 * (Real.pi * t)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private theorem phase_parts (t : ℝ) :
    (phase t).re ^ 2 + (phase t).im ^ 2 = 1 := by
  have hn : ‖phase t‖ ^ 2 = 1 := by rw [phase_norm, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at hn
  simpa only [pow_two] using hn

private theorem averaging_norm_sq (t : ℝ) :
    ‖averagingFactor t‖ ^ 2 = Real.cos (Real.pi * t) ^ 2 := by
  rw [averagingFactor, norm_div, div_pow, Complex.norm_two, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, zero_add]
  nlinarith only [phase_parts t, phase_re t, Real.cos_two_mul (Real.pi * t)]

private theorem factor_norm_sq (t : ℝ) :
    ‖lowPassFactor t‖ ^ 2 = 1 + 2 * Real.sin (Real.pi * t) ^ 2 := by
  have hab : a * b = -(1 / 2 : ℝ) := by
    unfold a b
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hab' : a ^ 2 + b ^ 2 = 2 := by
    unfold a b
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [lowPassFactor, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, zero_mul, sub_zero, add_zero, zero_add]
  calc
    (a + b * (phase t).re) * (a + b * (phase t).re) +
        (b * (phase t).im) * (b * (phase t).im) =
        a ^ 2 + b ^ 2 * ((phase t).re ^ 2 + (phase t).im ^ 2) +
          2 * (a * b) * (phase t).re := by ring
    _ = _ := by
      rw [phase_parts, mul_one, hab', hab, phase_re, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * t)]

theorem filter_norm_sq : filterNormSqType := by
  intro t
  change ‖m₀ t‖ ^ 2 = _
  rw [filter_factorization, norm_mul, mul_pow, norm_pow, factor_norm_sq]
  rw [show (‖averagingFactor t‖ ^ 2) ^ 2 = (Real.cos (Real.pi * t) ^ 2) ^ 2 by
    rw [averaging_norm_sq]]
  ring

theorem filter_complement : filterComplementType := by
  intro t
  rw [filter_norm_sq, filter_norm_sq, show Real.pi * (t + 1 / 2) =
    Real.pi * t + Real.pi / 2 by ring, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have h := Real.sin_sq_add_cos_sq (Real.pi * t)
  calc
    _ = (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2) ^ 2 +
      2 * Real.sin (Real.pi * t) ^ 2 * Real.cos (Real.pi * t) ^ 2 *
        (Real.sin (Real.pi * t) ^ 2 + Real.cos (Real.pi * t) ^ 2 - 1) := by ring
    _ = 1 := by rw [h]; ring

private theorem filter_periodic : Function.Periodic m₀ 1 := by
  intro t
  have hp : phase (t + 1) = phase t := by rw [phase_add, ← Int.cast_one, phase_int, mul_one]
  rw [filter_factorization, filter_factorization]
  simp only [averagingFactor, lowPassFactor, hp]

private theorem transform_zero {φ : ℝ → ℝ} (h : IsScalingFunction φ) :
    transform φ 0 = 1 := by
  rw [transform_eq_integral]
  simp only [mul_zero, phase_zero, one_mul, integral_complex_ofReal, h.2.2.2.2.1,
    Complex.ofReal_one]

private theorem transform_cont {φ : ℝ → ℝ} (h : IsScalingFunction φ) :
    Continuous (transform φ) :=
  transform_continuous (integrable_of_support h.1 h.2.1)

private theorem summable_integer_majorant (B : ℝ) :
    Summable (fun k : ℤ => B ^ 2 / (1 + |(k : ℝ)|) ^ 2) := by
  have hn : Summable (fun n : ℕ => B ^ 2 / (1 + (n : ℝ)) ^ 2) := by
    have hs := summable_pow_div_add (B ^ 2) 2 1 (by decide)
    simp only [Nat.cast_one, Real.norm_eq_abs] at hs
    exact hs.congr fun n => by rw [abs_of_nonneg (by positivity), add_comm]
  apply Summable.of_nat_of_neg
  · simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)] using hn
  · simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)] using hn

private theorem periodization_majorant {φ : ℝ → ℝ} (h : IsScalingFunction φ)
    {R : ℝ} (hR : 0 ≤ R) :
    ∃ B : ℝ, ∀ t : ℝ, |t| ≤ R → ∀ k : ℤ,
      ‖transform φ (t + k)‖ ^ 2 ≤ B ^ 2 / (1 + |(k : ℝ)|) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := h.2.2.2.2.2.2.2.2.2.2
  have hα := h.2.2.2.2.2.2.2.2.2.1
  refine ⟨C * (1 + R), fun t ht k => ?_⟩
  have hbase : 1 ≤ 1 + |t + (k : ℝ)| := by linarith [abs_nonneg (t + (k : ℝ))]
  have hdecay : ‖transform φ (t + k)‖ ≤ C / (1 + |t + k|) := by
    calc
      _ ≤ C * (1 + |t + k|) ^ (-decayExponent) := hbound _
      _ ≤ C * (1 + |t + k|) ^ (-1 : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hbase (by linarith)) hC.le
      _ = _ := by rw [Real.rpow_neg (by positivity), Real.rpow_one, div_eq_mul_inv]
  have hshift : |(k : ℝ)| ≤ |t + k| + |t| := by
    simpa [sub_eq_add_neg, abs_neg] using (abs_sub (t + (k : ℝ)) t)
  have hprod : 1 + |(k : ℝ)| ≤ (1 + R) * (1 + |t + k|) := by
    nlinarith [mul_nonneg hR (abs_nonneg (t + (k : ℝ)))]
  have hle : C / (1 + |t + k|) ≤ C * (1 + R) / (1 + |(k : ℝ)|) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left hprod hC.le]
  rw [← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hdecay.trans hle) 2

private theorem periodization_summable {φ : ℝ → ℝ} (h : IsScalingFunction φ) (t : ℝ) :
    Summable (fun k : ℤ => ‖transform φ (t + k)‖ ^ 2) := by
  obtain ⟨B, hB⟩ := periodization_majorant h (abs_nonneg t)
  exact (summable_integer_majorant B).of_nonneg_of_le (fun _ => sq_nonneg _)
    (hB t le_rfl)

private theorem periodization_uniform {φ : ℝ → ℝ} (h : IsScalingFunction φ) (u v : ℝ) :
    TendstoUniformlyOn
      (fun (s : Finset ℤ) (t : ℝ) => ∑ k ∈ s, ‖transform φ (t + k)‖ ^ 2)
      (periodization φ) atTop (Icc u v) := by
  obtain ⟨B, hB⟩ := periodization_majorant h (R := max |u| |v|)
    ((abs_nonneg u).trans (le_max_left _ _))
  apply tendstoUniformlyOn_tsum (summable_integer_majorant B)
  intro k t ht
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply hB t _ k
  have hu : -max |u| |v| ≤ u := by
    linarith [(neg_le_abs u).trans (le_max_left |u| |v|)]
  exact abs_le.2 ⟨hu.trans ht.1, ht.2.trans ((le_abs_self v).trans (le_max_right _ _))⟩

private theorem periodization_continuous {φ : ℝ → ℝ} (h : IsScalingFunction φ) :
    Continuous (periodization φ) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hOn := (periodization_uniform h (t - 1) (t + 1)).continuousOn
    (Frequently.of_forall fun s => (continuous_finsetSum s fun k _ =>
      ((transform_cont h).comp (continuous_id.add continuous_const)).norm.pow 2).continuousOn)
  exact hOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

private theorem periodization_periodic (φ : ℝ → ℝ) :
    Function.Periodic (periodization φ) 1 := by
  intro t
  unfold periodization Specs.AN06.Wavelets.Daubechies.periodization
  have he := (Equiv.addLeft (1 : ℤ)).tsum_eq (fun k : ℤ => ‖transform φ (t + k)‖ ^ 2)
  change (∑' k : ℤ, ‖transform φ (t + ((1 + k : ℤ) : ℝ))‖ ^ 2) = _ at he
  simpa only [Int.cast_add, Int.cast_one, ← add_assoc] using he

private theorem periodization_zero {φ : ℝ → ℝ} (h : IsScalingFunction φ) :
    periodization φ 0 = 1 := by
  unfold periodization Specs.AN06.Wavelets.Daubechies.periodization
  rw [tsum_eq_single (0 : ℤ)]
  · simp [transform_zero h]
  · intro k hk
    simp [h.2.2.2.2.2.2.2.2.1 k hk]

private theorem filter_int_add (t : ℝ) (k : ℤ) : m₀ (t + k) = m₀ t := by
  simpa only [mul_one] using (filter_periodic.int_mul k) t

private theorem periodization_refine {φ : ℝ → ℝ} (h : IsScalingFunction φ) (t : ℝ) :
    periodization φ t =
      ‖m₀ (t / 2)‖ ^ 2 * periodization φ (t / 2) +
      ‖m₀ (t / 2 + 1 / 2)‖ ^ 2 * periodization φ (t / 2 + 1 / 2) := by
  let e : Fin 2 × ℤ ≃ ℤ := (Equiv.prodComm _ _).trans (Int.divModEquiv 2).symm
  let f : ℤ → ℝ := fun k => ‖transform φ (t + k)‖ ^ 2
  have hs : Summable (fun p => f (e p)) := (periodization_summable h t).comp_injective e.injective
  have href (x : ℝ) : transform φ (2 * x) = m₀ x * transform φ x := h.2.2.2.2.2.2.2.1 x
  have hsplit (i : Fin 2) :
      (∑' k : ℤ, f (e (i, k))) =
        ‖m₀ (t / 2 + (i : ℕ) / 2)‖ ^ 2 * periodization φ (t / 2 + (i : ℕ) / 2) := by
    change _ = _ * ∑' k : ℤ, ‖transform φ (t / 2 + (i : ℕ) / 2 + k)‖ ^ 2
    rw [← tsum_mul_left]
    apply tsum_congr
    intro k
    have he : ((e (i, k) : ℤ) : ℝ) = (k : ℝ) * 2 + (i : ℕ) := by
      change (((Int.divModEquiv 2).symm (k, i) : ℤ) : ℝ) = _
      rw [Int.divModEquiv_symm_apply]
      push_cast
      rfl
    dsimp only [f]
    rw [he, show t + ((k : ℝ) * 2 + (i : ℕ)) =
      2 * (t / 2 + (i : ℕ) / 2 + k) by ring, href, filter_int_add, norm_mul, mul_pow]
  change (∑' k : ℤ, f k) = _
  rw [← e.tsum_eq f, hs.tsum_prod, tsum_fintype, Fin.sum_univ_two, hsplit, hsplit]
  norm_num

private theorem filter_half_pos {t : ℝ} (ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    0 < ‖m₀ (t / 2)‖ ^ 2 := by
  rw [filter_norm_sq]
  have hcos : 0 < Real.cos (Real.pi * (t / 2)) := by
    apply Real.cos_pos_of_mem_Ioo
    have h₁ := mul_lt_mul_of_pos_left (show -(1 / 2 : ℝ) < t / 2 by linarith [ht.1]) Real.pi_pos
    have h₂ := mul_lt_mul_of_pos_left (show t / 2 < (1 / 2 : ℝ) by linarith [ht.2]) Real.pi_pos
    exact ⟨by linarith, by linarith⟩
  positivity

/-- A continuous periodic solution of the refinement averaging equation attains
its maximum at zero. Applying this to its negative treats the minimum. -/
private theorem le_at_zero_of_refinement {g : ℝ → ℝ} (hc : Continuous g)
    (hp : Function.Periodic g 1)
    (href : ∀ t : ℝ, g t =
      ‖m₀ (t / 2)‖ ^ 2 * g (t / 2) +
      ‖m₀ (t / 2 + 1 / 2)‖ ^ 2 * g (t / 2 + 1 / 2)) (t : ℝ) : g t ≤ g 0 := by
  let J := Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hJ : J.Nonempty := ⟨0, by constructor <;> norm_num⟩
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn hJ hc.continuousOn
  have hglobal (x : ℝ) : g x ≤ g u := by
    let y := Int.fract (x + 1 / 2) - 1 / 2
    have hy : y ∈ J := ⟨by dsimp [y]; linarith [Int.fract_nonneg (x + 1 / 2)],
      by dsimp [y]; linarith [Int.fract_lt_one (x + 1 / 2)]⟩
    have hxy : y + (⌊x + 1 / 2⌋ : ℤ) = x := by
      dsimp [y]
      linarith [Int.fract_add_floor (x + 1 / 2)]
    have he := (hp.int_mul ⌊x + 1 / 2⌋) y
    change g (y + (⌊x + 1 / 2⌋ : ℤ) * 1) = g y at he
    rw [mul_one, hxy] at he
    exact he ▸ isMaxOn_iff.mp hmax y hy
  have hstep (x : ℝ) (hx : x ∈ J) (he : g x = g u) : x / 2 ∈ J ∧ g (x / 2) = g u := by
    have hx' : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := hx
    constructor
    · exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    · apply le_antisymm (hglobal _)
      by_contra! hlt
      have hw := filter_complement (x / 2)
      have hf := href x
      have h₁ := mul_lt_mul_of_pos_left hlt (filter_half_pos hx')
      have h₂ := mul_le_mul_of_nonneg_left (hglobal (x / 2 + 1 / 2))
        (sq_nonneg ‖m₀ (x / 2 + 1 / 2)‖)
      rw [he] at hf
      nlinarith [congrArg (· * g u) hw]
  have hiter (n : ℕ) : u * (1 / 2 : ℝ) ^ n ∈ J ∧ g (u * (1 / 2 : ℝ) ^ n) = g u := by
    induction n with
    | zero => simpa only [pow_zero, mul_one, and_true] using hu
    | succ n ih =>
      rw [pow_succ, show u * ((1 / 2 : ℝ) ^ n * (1 / 2)) = u * (1 / 2) ^ n / 2 by ring]
      exact hstep _ ih.1 ih.2
  have hlim : Tendsto (fun n : ℕ => u * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num))
  have hglim : Tendsto (fun n : ℕ => g (u * (1 / 2 : ℝ) ^ n)) atTop (𝓝 (g 0)) :=
    hc.continuousAt.tendsto.comp hlim
  have hconst : Tendsto (fun n : ℕ => g (u * (1 / 2 : ℝ) ^ n)) atTop (𝓝 (g u)) :=
    tendsto_const_nhds.congr fun n => (hiter n).2.symm
  rw [tendsto_nhds_unique hglim hconst]
  exact hglobal t

theorem periodization_properties : periodizationPropertiesType := by
  intro φ h
  refine ⟨periodization_uniform h, periodization_continuous h, periodization_periodic φ,
    periodization_zero h, periodization_refine h, fun t => ?_⟩
  have hle := le_at_zero_of_refinement (periodization_continuous h)
    (periodization_periodic φ) (periodization_refine h) t
  have hge := le_at_zero_of_refinement (periodization_continuous h).neg
    (fun x => congrArg Neg.neg (periodization_periodic φ x))
    (fun x => by simp only [Pi.neg_apply]; rw [periodization_refine h x]; ring) t
  change -periodization φ t ≤ -periodization φ 0 at hge
  exact (le_antisymm hle (neg_le_neg_iff.mp hge)).trans (periodization_zero h)

private theorem integral_translate_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (k : ℤ) :
    (∫ t in Ico (0 : ℝ) 1, f (t + k)) = ∫ t in Ico (k : ℝ) (k + 1), f t := by
  simp only [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (show (0 : ℝ) ≤ 1 by norm_num), ← intervalIntegral.integral_of_le
    (show (k : ℝ) ≤ k + 1 by linarith)]
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1 : ℝ)]

/-- Partition the real line into the translates of the unit interval. -/
private theorem integral_eq_integral_periodization {f : ℝ → ℂ}
    (hc : Continuous f) (hf : Integrable f) :
    (∫ t, f t) = ∫ t in Ico (0 : ℝ) 1, ∑' k : ℤ, f (t + k) := by
  have hsum : HasSum (fun k : ℤ => ∫ t in Ico (k : ℝ) (k + 1), f t) (∫ t, f t) := by
    simpa only [iUnion_Ico_intCast, Measure.restrict_univ] using
      hasSum_integral_iUnion (fun _ : ℤ => measurableSet_Ico)
        (pairwise_disjoint_Ico_intCast ℝ) hf.integrableOn
  have hsum_norm : Summable (fun k : ℤ => ∫ t in Ico (k : ℝ) (k + 1), ‖f t‖) :=
    (hasSum_integral_iUnion (fun _ : ℤ => measurableSet_Ico)
      (pairwise_disjoint_Ico_intCast ℝ) hf.norm.integrableOn).summable
  rw [← hsum.tsum_eq]
  simp_rw [← integral_translate_unit]
  apply integral_tsum_of_summable_integral_norm
  · intro k
    exact (hc.comp (continuous_id.add continuous_const)).integrableOn_Icc.mono_set Ico_subset_Icc_self
  · exact hsum_norm.congr fun k => (integral_translate_unit (fun t => ‖f t‖) k).symm

private theorem phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]
  ring

private theorem frequency_inner (z : ℂ) (k l : ℤ) (t : ℝ) :
    ⟪phase ((k : ℝ) * t) * z, phase ((l : ℝ) * t) * z⟫ =
      phase (((l - k : ℤ) : ℝ) * t) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.inner_apply, map_mul, phase_conj, Complex.sq_norm, ← Complex.mul_conj,
    Int.cast_sub, sub_mul, sub_eq_add_neg, phase_add]
  ring

/-- The integral representative of the transformed L² translate. -/
private theorem fourier_translate_ae {φ : ℝ → ℝ} (h : IsScalingFunction φ) (k : ℤ) :
    (Lp.fourierTransformₗᵢ ℝ ℂ (integerTranslate φ h k) : ℝ → ℂ) =ᵐ[volume]
      fun t => phase ((k : ℝ) * t) * transform φ t := by
  have hpres := measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)
  have hm : MemLp (fun x : ℝ => (φ (x - k) : ℂ)) 2 volume :=
    h.2.2.2.1.ofReal.comp_measurePreserving hpres
  have hi : Integrable (fun x : ℝ => (φ (x - k) : ℂ)) :=
    hpres.integrable_comp_of_integrable (integrable_of_support h.1 h.2.1)
  -- Use the real-line specialization of the compatibility theorem behind C01-Plancherel.
  have he := P102.U3.Plancherel.integral_compatibility (V := ℝ) (H := ℂ)
    (fun x : ℝ => (φ (x - k) : ℂ)) hm hi
  exact he.trans (.of_forall (transform_shift φ (k : ℝ)))

theorem translate_inner : translateInnerType := by
  intro φ h k l
  change ⟪integerTranslate φ h k, integerTranslate φ h l⟫ = _
  let d := l - k
  let F : ℝ → ℂ := fun t => phase ((d : ℝ) * t) * ((‖transform φ t‖ ^ 2 : ℝ) : ℂ)
  let T := Lp.fourierTransformₗᵢ ℝ ℂ
  have hrep : (fun t : ℝ => ⟪T (integerTranslate φ h k) t, T (integerTranslate φ h l) t⟫)
      =ᵐ[volume] F := by
    filter_upwards [fourier_translate_ae h k, fourier_translate_ae h l] with t hk hl
    rw [show T (integerTranslate φ h k) t = _ from hk, show T (integerTranslate φ h l) t = _ from hl]
    exact frequency_inner (transform φ t) k l t
  have hc : Continuous F := (phase_continuous.comp (continuous_const.mul continuous_id)).mul
    (Complex.continuous_ofReal.comp ((transform_cont h).norm.pow 2))
  have hi : Integrable F := (L2.integrable_inner _ _).congr hrep
  rw [← T.inner_map_map, L2.inner_def, integral_congr_ae hrep, integral_eq_integral_periodization hc hi]
  congr 1
  funext t
  have hshift (j : ℤ) : phase ((d : ℝ) * (t + j)) = phase ((d : ℝ) * t) := by
    rw [mul_add, phase_add, ← Int.cast_mul, phase_int, mul_one]
  simp only [F, hshift]
  rw [tsum_mul_left]
  unfold Specs.AN06.Wavelets.Daubechies.periodization
  rw [Complex.ofReal_tsum]

private theorem integral_phase_unit (d : ℤ) :
    (∫ t in Ico (0 : ℝ) 1, phase ((d : ℝ) * t)) = if d = 0 then 1 else 0 := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le h01]
  by_cases hd : d = 0
  · simp [hd, phase_zero]
  · rw [ite_eq_right hd]
    let c : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (d : ℂ)
    have hphase (t : ℝ) : phase ((d : ℝ) * t) = Complex.exp (c * t) := by
      unfold phase c
      push_cast
      ring_nf
    simp_rw [hphase]
    rw [integral_exp_mul_complex (show c ≠ 0 by
      dsimp [c]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hd))]
    rw [← hphase, ← hphase]
    simp [phase_int, phase_zero]

theorem translates_orthonormal : translatesOrthonormalType := by
  intro φ h
  apply orthonormal_iff_ite.mpr
  intro k l
  rw [translate_inner φ h k l]
  simp only [(periodization_properties φ h).2.2.2.2.2, Complex.ofReal_one, mul_one,
    integral_phase_unit, sub_eq_zero, eq_comm (a := l) (b := k)]

end

end AN06.Wavelets.Daubechies

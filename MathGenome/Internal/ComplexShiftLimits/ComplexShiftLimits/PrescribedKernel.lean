import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrescribedKernel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.WithDensity

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ComplexConjugate NNReal

namespace ComplexShiftLimits

open NoiseSpec (PartSize)
open NoiseDataSpec (Angle principalAngle)
open PrescribedKernelSpec

noncomputable section

set_option maxHeartbeats 500000

private instance : IsProbabilityMeasure circleHaar := by
  constructor
  rw [circleHaar, ← PositiveCompacts.coe_top (α := Circle)]
  exact Measure.haarMeasure_self

private instance : Measure.IsMulLeftInvariant circleHaar :=
  inferInstanceAs (Measure.IsMulLeftInvariant (Measure.haarMeasure (⊤ : PositiveCompacts Circle)))

private def angleExp (θ : Angle) : Circle := Circle.exp (θ : ℝ)

private theorem measurable_angleExp : Measurable angleExp :=
  Circle.exp.continuous.measurable.comp measurable_subtype_coe

private theorem measurable_principalAngle : Measurable principalAngle :=
  (Complex.measurable_arg.comp measurable_subtype_coe).subtype_mk

private theorem angleExp_principalAngle (z : Circle) : angleExp (principalAngle z) = z :=
  Circle.exp_arg z

private theorem circleExp_zpow (t : ℝ) (b : ℤ) :
    (Circle.exp t : ℂ) ^ b = Complex.exp ((b : ℂ) * (t : ℂ) * Complex.I) := by
  rw [Circle.coe_exp, ← Complex.exp_int_mul, mul_assoc]

private theorem haarMoment (b : ℤ) :
    (∫ z : Circle, (z : ℂ) ^ b ∂circleHaar) = if b = 0 then 1 else 0 := by
  split_ifs with hb
  · simp [hb]
  let a := Circle.exp (Real.pi / (b : ℝ))
  have ha : (a : ℂ) ^ b = -1 := by
    change (Circle.exp (Real.pi / (b : ℝ)) : ℂ) ^ b = -1
    rw [circleExp_zpow, Complex.ofReal_div, Complex.ofReal_intCast, mul_div_cancel₀]
    · exact Complex.exp_pi_mul_I
    · exact_mod_cast hb
  have h := integral_mul_left_eq_self (μ := circleHaar) (fun z : Circle => (z : ℂ) ^ b) a
  simp only [Circle.coe_mul, mul_zpow, ha, integral_const_mul] at h
  linear_combination - (1 / 2 : ℂ) * h

private def markVariance (x : PartSize) : ℝ≥0 :=
  ⟨12 * (x : ℝ), mul_nonneg (by norm_num : (0 : ℝ) ≤ 12) (show 0 < (x : ℝ) from x.property.1).le⟩

private def smallAngle (t : ℝ) : Angle := principalAngle (Circle.exp t)

private theorem measurable_smallAngle : Measurable smallAngle :=
  measurable_principalAngle.comp Circle.exp.continuous.measurable

private def smallKernel : Kernel PartSize Angle where
  toFun x := (gaussianReal 0 (markVariance x)).map smallAngle
  measurable' := by
    apply (Measure.measurable_map _ measurable_smallAngle).comp
    have hm : Measurable markVariance :=
      (measurable_const.mul measurable_subtype_coe).subtype_mk
    exact measurable_gaussianReal.comp (measurable_const.prodMk hm)

private instance : IsMarkovKernel smallKernel :=
  ⟨fun x => (Measure.isProbabilityMeasure_map_iff (μ := gaussianReal 0 (markVariance x))
    measurable_smallAngle.aemeasurable).2 inferInstance⟩

private theorem smallMoment (x : PartSize) (b : ℤ) :
    (∫ θ, (angleExp θ : ℂ) ^ b ∂smallKernel x) = heatMoment x b := by
  change (∫ θ, (angleExp θ : ℂ) ^ b ∂(gaussianReal 0 (markVariance x)).map smallAngle) = _
  have hm : Measurable (fun θ => (angleExp θ : ℂ) ^ b) :=
    ((continuous_subtype_val : Continuous ((↑) : Circle → ℂ)).zpow₀ b
      (fun z => Or.inl (Circle.coe_ne_zero z))).measurable.comp measurable_angleExp
  rw [integral_map measurable_smallAngle.aemeasurable hm.aestronglyMeasurable]
  simp only [smallAngle, angleExp_principalAngle, circleExp_zpow]
  simp_rw [← Complex.ofReal_intCast]
  rw [← charFun_apply_real, charFun_gaussianReal, heatMoment, Complex.ofReal_exp]
  congr 1
  change (b : ℂ) * 0 * Complex.I - ((12 * (x : ℝ) : ℝ) : ℂ) *
    ((b : ℝ) : ℂ) ^ 2 / 2 = _
  push_cast
  ring

private theorem smallAngle_bound (t : ℝ) : |(smallAngle t : ℝ)| ≤ |t| := by
  by_cases ht : |t| < Real.pi
  · have h := abs_lt.mp ht
    change |Complex.arg (Circle.exp t : ℂ)| ≤ |t|
    rw [Circle.arg_exp h.1 h.2.le]
  · exact (Complex.abs_arg_le_pi _).trans (le_of_not_gt ht)

private theorem smallEnergy (x : PartSize) :
    (∫ θ, (θ : ℝ) ^ 2 ∂smallKernel x) ≤ 12 * (x : ℝ) := by
  let μ := gaussianReal 0 (markVariance x)
  change (∫ θ : Angle, (θ : ℝ) ^ 2 ∂μ.map smallAngle) ≤ _
  rw [integral_map measurable_smallAngle.aemeasurable (by fun_prop)]
  have hi : Integrable (fun t : ℝ => t ^ 2) μ := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := markVariance x) 2).integrable_norm_pow'
    simpa [Real.norm_eq_abs, sq_abs] using h
  calc
    (∫ t, (smallAngle t : ℝ) ^ 2 ∂μ) ≤ ∫ t, t ^ 2 ∂μ := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ (fun _ => sq_nonneg _)
      · exact hi
      · exact ae_of_all _ (fun t => sq_le_sq.mpr (smallAngle_bound t))
    _ = 12 * (x : ℝ) := by
      have hv := variance_fun_id_gaussianReal (μ := 0) (v := markVariance x)
      rw [variance_eq_integral (X := fun t : ℝ => t) measurable_id.aemeasurable] at hv
      rw [integral_id_gaussianReal] at hv
      calc
        (∫ t, t ^ 2 ∂μ) = (markVariance x : ℝ) := by simpa only [sub_zero] using hv
        _ = 12 * (x : ℝ) := rfl

private def geometricBound (b : ℤ) : ℝ :=
  if b = 0 then 0 else 2 * (1 / 8) ^ b.natAbs

private theorem geometricBound_summable : Summable geometricBound := by
  have h : Summable (fun n : ℕ => 2 * (1 / 8 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/8)
      (by norm_num : (1 / 8 : ℝ) < 1)).mul_left 2
  have hn : Summable (fun n : ℕ => geometricBound (n : ℤ)) := by
    apply h.of_nonneg_of_le
    · intro n
      unfold geometricBound
      split_ifs <;> positivity
    · intro n
      unfold geometricBound
      simp only [Int.natAbs_natCast]
      split_ifs
      · positivity
      · rfl
  exact hn.of_nat_of_neg (by simpa [geometricBound] using hn)

private theorem geometricBound_sum : (∑' b : ℤ, geometricBound b) = 4 / 7 := by
  have he : geometricBound.Even := by intro b; simp [geometricBound]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat he geometricBound_summable]
  have hs : (∑' n : ℕ+, geometricBound (n : ℕ)) = 2 / 7 := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => geometricBound n)]
    have hterm (n : ℕ) : geometricBound ((n + 1 : ℕ) : ℤ) =
        (1 / 4 : ℝ) * (1 / 8) ^ n := by
      have hn : ((n + 1 : ℕ) : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [geometricBound, ite_eq_right hn, Int.natAbs_natCast, pow_succ]
      ring
    simp_rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/8)
      (by norm_num : (1 / 8 : ℝ) < 1)]
    norm_num
  rw [hs]
  norm_num [geometricBound]

private theorem heatBound (x : PartSize) (hx : (1 / 2 : ℝ) ≤ x)
    (b : ℤ) : ‖heatMoment x b‖ ≤ (1 / 8 : ℝ) ^ b.natAbs := by
  have hsq : (b.natAbs : ℝ) ≤ (b : ℝ)^2 := by
    have h : (b.natAbs : ℝ) ≤ (b.natAbs : ℝ) * (b.natAbs : ℝ) := by
      exact_mod_cast Nat.le_mul_self b.natAbs
    simpa [pow_two, abs_mul_abs_self] using h
  rw [heatMoment, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    Real.exp (-6 * (b : ℝ)^2 * (x : ℝ)) ≤ Real.exp ((b.natAbs : ℝ) * (-3)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sq_nonneg (b : ℝ)) (sub_nonneg.mpr hx)]
    _ ≤ (1 / 8 : ℝ) ^ b.natAbs := by
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_neg, show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have hp : (8 : ℝ) < Real.exp 1 ^ 3 := by
        nlinarith [Real.exp_one_gt_two, sq_nonneg (Real.exp 1 - 2)]
      simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 8) hp.le

private theorem coefficient_bound (c : ℤ → ℂ) (hc : Admissible c) (b : ℤ) :
    ‖(c b - 1 + (Real.log 2 : ℂ)) / (Real.log 2 : ℂ)‖ ≤ 2 := by
  let p := Real.log 2
  have hp : 2 / 3 < p := by dsimp [p]; linarith [Real.log_two_gt_d9]
  have hp' : p < 1 := by dsimp [p]; linarith [Real.log_two_lt_d9]
  change ‖(c b - 1 + (p : ℂ)) / (p : ℂ)‖ ≤ 2
  rw [show c b - 1 + (p : ℂ) = c b - ((1 - p : ℝ) : ℂ) by push_cast; ring,
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < p),
    div_le_iff₀ (by linarith : 0 < p)]
  calc
    ‖c b - ((1 - p : ℝ) : ℂ)‖ ≤ ‖c b‖ + ‖((1 - p : ℝ) : ℂ)‖ := norm_sub_le _ _
    _ ≤ 2 * p := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
      linarith [hc.2.2 b]

private def mode (c : ℤ → ℂ) (x : PartSize) (b : ℤ) (z : Circle) : ℂ :=
  largeMoment c x b * (z : ℂ) ^ (-b)

private def tailMode (c : ℤ → ℂ) (x : PartSize) (b : ℤ) (z : Circle) : ℂ :=
  if b = 0 then 0 else mode c x b z

private theorem tailMode_bound {x : PartSize} (hc : Admissible c) (hx : (1 / 2 : ℝ) ≤ x)
    (b : ℤ) (z : Circle) : ‖tailMode c x b z‖ ≤ geometricBound b := by
  by_cases hb : b = 0
  · simp [hb, tailMode, geometricBound]
  simp only [tailMode, geometricBound, mode, largeMoment, hb, ite_false, norm_mul, norm_zpow,
    Circle.norm_coe, one_zpow, mul_one]
  exact mul_le_mul (coefficient_bound c hc b) (heatBound x hx b) (norm_nonneg _) (by norm_num)

private theorem mode_eq (c : ℤ → ℂ) (x : PartSize) (b : ℤ) (z : Circle) :
    mode c x b z = tailMode c x b z + (if b = 0 then 1 else 0) := by
  by_cases hb : b = 0 <;> simp [hb, mode, tailMode, largeMoment]

private theorem summable_zeroMode {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (v : E) : Summable (fun b : ℤ => if b = 0 then v else 0) :=
  summable_of_ne_finset_zero (s := {0}) (fun b hb => ite_eq_right (by simpa using hb))

private theorem mode_norm_summable {x : PartSize} (hc : Admissible c) (hx : (1 / 2 : ℝ) ≤ x) (z : Circle) :
    Summable (fun b : ℤ => ‖mode c x b z‖) := by
  apply (geometricBound_summable.add
    (summable_zeroMode (1 : ℝ))).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro b
  by_cases hb : b = 0
  · subst b
    simp [mode, largeMoment, geometricBound]
  · simpa [tailMode, hb] using tailMode_bound hc hx b z

private theorem density_pos {x : PartSize} (hc : Admissible c) (hx : (1 / 2 : ℝ) ≤ x) (z : Circle) :
    0 < density c x z := by
  have hnorm := geometricBound_summable.of_nonneg_of_le
    (fun b => norm_nonneg (tailMode c x b z)) (fun b => tailMode_bound hc hx b z)
  have htail : ‖∑' b, tailMode c x b z‖ ≤ 4 / 7 := by
    refine (norm_tsum_le_tsum_norm hnorm).trans ?_
    rw [← geometricBound_sum]
    exact hnorm.tsum_le_tsum (fun b => tailMode_bound hc hx b z) geometricBound_summable
  unfold density densitySeries
  change 0 < (∑' b, mode c x b z).re
  simp_rw [mode_eq]
  have hzero : (∑' b : ℤ, if b = 0 then (1 : ℂ) else 0) = 1 := by
    rw [tsum_eq_single (0 : ℤ) (fun b hb => ite_eq_right hb)]
    simp
  rw [hnorm.of_norm.tsum_add (summable_zeroMode (1 : ℂ)), hzero]
  simp only [Complex.add_re, Complex.one_re]
  have h := Complex.abs_re_le_norm (∑' b, tailMode c x b z)
  linarith [neg_abs_le (∑' b, tailMode c x b z).re]

private theorem largeMoment_neg (hc : Admissible c) (x : PartSize) (b : ℤ) :
    largeMoment c x (-b) = conj (largeMoment c x b) := by
  by_cases hb : b = 0
  · simp [hb, largeMoment]
  have hn : -b ≠ 0 := neg_ne_zero.mpr hb
  simp only [largeMoment, ite_eq_right hb, ite_eq_right hn, hc.2.1, heatMoment,
    Int.cast_neg, neg_sq, map_mul, map_div₀, map_add, map_sub, map_one, Complex.conj_ofReal]

private theorem density_real (hc : Admissible c) (x : PartSize) (z : Circle) :
    (density c x z : ℂ) = densitySeries c x z := by
  change ((densitySeries c x z).re : ℂ) = densitySeries c x z
  apply Complex.conj_eq_iff_re.mp
  unfold densitySeries
  rw [Complex.conj_tsum]
  calc
    (∑' b : ℤ, conj (largeMoment c x b * (z : ℂ) ^ (-b))) =
        ∑' b : ℤ, largeMoment c x (-b) * (z : ℂ) ^ (-(-b)) := by
      apply tsum_congr
      intro b
      rw [map_mul, map_zpow₀, ← largeMoment_neg hc, ← Circle.coe_inv_eq_conj,
        Circle.coe_inv, inv_zpow, ← zpow_neg]
    _ = _ := (Equiv.neg ℤ).tsum_eq (fun b => largeMoment c x b * (z : ℂ) ^ (-b))

private theorem continuous_circlePower (b : ℤ) : Continuous (fun z : Circle => (z : ℂ) ^ b) :=
  (continuous_subtype_val : Continuous ((↑) : Circle → ℂ)).zpow₀ b
    (fun z => Or.inl (Circle.coe_ne_zero z))

private theorem continuous_mode (c : ℤ → ℂ) (b : ℤ) :
    Continuous (fun p : PartSize × Circle => mode c p.1 b p.2) := by
  by_cases hb : b = 0
  · simpa [hb, mode, largeMoment] using (continuous_const : Continuous (fun _ : PartSize × Circle => (1 : ℂ)))
  simp only [mode, largeMoment, ite_eq_right hb, heatMoment]
  have hx : Continuous (fun p : PartSize × Circle => (p.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have he : Continuous (fun p : PartSize × Circle =>
      (Real.exp (-6 * (b : ℝ) ^ 2 * (p.1 : ℝ)) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_const.mul hx).rexp)
  exact (continuous_const.mul he).mul ((continuous_circlePower _).comp continuous_snd)

private theorem density_integral_character {x : PartSize} (hc : Admissible c)
    (hx : (1 / 2 : ℝ) ≤ x) (b : ℤ) :
    (∫ z : Circle, (density c x z : ℂ) * (z : ℂ) ^ b ∂circleHaar) = largeMoment c x b := by
  let F (j : ℤ) (z : Circle) : ℂ := mode c x j z * (z : ℂ) ^ b
  have hFnorm (j : ℤ) (z : Circle) : ‖F j z‖ = ‖largeMoment c x j‖ := by
    simp [F, mode, norm_zpow]
  have hsum : Summable (fun j : ℤ => ∫ z, ‖F j z‖ ∂circleHaar) := by
    simp_rw [hFnorm]
    simpa [mode] using mode_norm_summable hc hx (1 : Circle)
  have hFi (j : ℤ) : Integrable (F j) circleHaar := by
    have hm := (continuous_mode c j).comp
      ((continuous_const : Continuous (fun _ : Circle => x)).prodMk continuous_id)
    exact (hm.mul (continuous_circlePower b)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [density_real hc, densitySeries, ← tsum_mul_right]
  change (∫ z, (∑' j, F j z) ∂circleHaar) = _
  rw [← integral_tsum_of_summable_integral_norm hFi hsum]
  have hint (j : ℤ) : (∫ z, F j z ∂circleHaar) =
      if j = b then largeMoment c x b else 0 := by
    have hp (z : Circle) : F j z = largeMoment c x j * (z : ℂ) ^ (-j + b) := by
      change mode c x j z * (z : ℂ) ^ b = _
      rw [mode, zpow_add₀ (Circle.coe_ne_zero z), mul_assoc]
    simp_rw [hp, integral_const_mul, haarMoment]
    by_cases hj : j = b
    · simp [hj]
    · have hne : -j + b ≠ 0 := by omega
      simp [hj, hne]
  simp_rw [hint]
  rw [tsum_eq_single b (fun j hj => ite_eq_right hj)]
  simp

private theorem density_mass {x : PartSize} (hc : Admissible c) (hx : (1 / 2 : ℝ) ≤ x) :
    (∫ z, density c x z ∂circleHaar) = 1 := by
  have h := density_integral_character hc hx 0
  simp [largeMoment, integral_complex_ofReal] at h
  exact_mod_cast h

/-- The large-part Fourier series is real, strictly positive, and normalized. -/
theorem largeDensity : largeDensityStatement := by
  intro c hc x hx
  exact ⟨fun z => ⟨mode_norm_summable hc hx.le z, density_real hc x z, density_pos hc hx.le z⟩,
    density_mass hc hx.le⟩

private def clampSize (x : PartSize) : PartSize :=
  ⟨max (x : ℝ) (1 / 2), x.property.1.trans_le (le_max_left _ _),
    max_le x.property.2 (by norm_num)⟩

private theorem continuous_clampSize : Continuous clampSize :=
  (continuous_subtype_val.max continuous_const).subtype_mk _

private theorem half_le_clampSize (x : PartSize) : (1 / 2 : ℝ) ≤ (clampSize x : ℝ) :=
  le_max_right _ _

private theorem clampSize_eq (x : PartSize) (hx : (1 / 2 : ℝ) ≤ x) : clampSize x = x :=
  Subtype.ext (max_eq_left hx)

private theorem continuous_clampedDensity (hc : Admissible c) :
    Continuous (fun p : PartSize × Circle => density c (clampSize p.1) p.2) := by
  unfold density densitySeries
  apply Complex.continuous_re.comp
  change Continuous (fun p : PartSize × Circle => ∑' b : ℤ, mode c (clampSize p.1) b p.2)
  apply continuous_tsum (f := fun b (p : PartSize × Circle) => mode c (clampSize p.1) b p.2)
    (u := fun b : ℤ => geometricBound b + if b = 0 then 1 else 0)
  · intro b
    exact (continuous_mode c b).comp
      ((continuous_clampSize.comp continuous_fst).prodMk continuous_snd)
  · exact geometricBound_summable.add (summable_zeroMode (1 : ℝ))
  · intro b p
    change ‖mode c (clampSize p.1) b p.2‖ ≤ _
    by_cases hb : b = 0
    · subst b
      simp [mode, largeMoment, geometricBound]
    · simpa [tailMode, hb] using tailMode_bound hc (half_le_clampSize p.1) b p.2

private def largeCircleKernel (c : ℤ → ℂ) (hc : Admissible c) : Kernel PartSize Circle where
  toFun x := circleHaar.withDensity (fun z => ENNReal.ofReal (density c (clampSize x) z))
  measurable' := measurable_withDensity
    (continuous_clampedDensity hc).measurable.ennreal_ofReal

private theorem continuous_clampedDensity_section (hc : Admissible c) (x : PartSize) :
    Continuous (fun z : Circle => density c (clampSize x) z) := by
  have hpair : Continuous (fun z : Circle => ((x, z) : PartSize × Circle)) := by
    exact Continuous.prodMk_right (X := PartSize) (Y := Circle) x
  have hcomp := (continuous_clampedDensity hc).comp hpair
  exact hcomp

private instance (c : ℤ → ℂ) (hc : Admissible c) : IsMarkovKernel (largeCircleKernel c hc) := by
  constructor
  intro x
  constructor
  change circleHaar.withDensity (fun z => ENNReal.ofReal (density c (clampSize x) z)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal, density_mass hc (half_le_clampSize x), ENNReal.ofReal_one]
  · exact (continuous_clampedDensity_section hc x).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ae_of_all _ (fun z => (density_pos hc (half_le_clampSize x) z).le)

private theorem largeCircleMoment {x : PartSize} (hc : Admissible c) (hx : (1 / 2 : ℝ) ≤ (x : ℝ))
    (b : ℤ) : (∫ z, (z : ℂ) ^ b ∂largeCircleKernel c hc x) = largeMoment c x b := by
  have hm := (continuous_clampedDensity_section hc x).measurable.ennreal_ofReal
  change (∫ z, (z : ℂ) ^ b ∂circleHaar.withDensity
    (fun z => ENNReal.ofReal (density c (clampSize x) z))) = _
  rw [integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp_rw [ENNReal.toReal_ofReal (density_pos hc (half_le_clampSize x) _).le, Complex.real_smul]
  rw [clampSize_eq x hx, density_integral_character hc hx]

/-- Principal-angle marks with the prescribed Fourier moments on both size ranges. -/
theorem prescribedMarkKernel : prescribedMarkKernelStatement := by
  intro c hc
  let large := (largeCircleKernel c hc).map principalAngle
  have : IsMarkovKernel large := Kernel.IsMarkovKernel.map _ measurable_principalAngle
  let smallSet : Set PartSize := {x | (x : ℝ) ≤ 1 / 2}
  have hs : MeasurableSet smallSet := measurable_subtype_coe measurableSet_Iic
  let κ := Kernel.piecewise hs smallKernel large
  have hmark : IsMarkovKernel κ := inferInstance
  refine ⟨κ, hmark, ?_, ?_⟩
  · intro x hx
    have hk : κ x = smallKernel x := by
      change Kernel.piecewise hs smallKernel large x = smallKernel x
      rw [Kernel.piecewise_apply, ite_eq_left (show x ∈ smallSet from hx)]
    rw [hk]
    exact ⟨smallMoment x, smallEnergy x⟩
  · intro x hx
    have hk : κ x = (largeCircleKernel c hc x).map principalAngle := by
      change Kernel.piecewise hs smallKernel large x = _
      rw [Kernel.piecewise_apply, ite_eq_right (show x ∉ smallSet from not_le.mpr hx)]
      exact Kernel.map_apply _ measurable_principalAngle x
    have hmap : (κ x).map angleExp = largeCircleKernel c hc x := by
      rw [hk, Measure.map_map measurable_angleExp measurable_principalAngle]
      simp [Function.comp_def, angleExp_principalAngle]
    constructor
    · intro b
      change (∫ θ, (angleExp θ : ℂ) ^ b ∂κ x) = _
      rw [← integral_map measurable_angleExp.aemeasurable
        (continuous_circlePower b).aestronglyMeasurable, hmap]
      exact largeCircleMoment hc hx.le b
    · change (κ x).map angleExp = _
      rw [hmap]
      change circleHaar.withDensity (fun z => ENNReal.ofReal (density c (clampSize x) z)) = _
      rw [clampSize_eq x hx.le]

end
end ComplexShiftLimits

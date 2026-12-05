import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Young
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.DifferenceNorm
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.SmoothPieces
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.DifferenceToBesov
import Mathlib.Algebra.Order.Floor.Semiring

open MeasureTheory Filter
open scoped ENNReal

namespace AN06.FunctionSpaces

open AN06.Fourier (Euclidean)
open AN06.Fourier.Tempered (regularLp)

noncomputable section

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem translateLp_zero_shift (f : EuclideanLp d p) : translateLp 0 f = f := by
  apply Lp.ext
  simpa only [add_zero] using translateLp_ae 0 f

omit [Fact (1 ≤ p)] in
private theorem translateLp_add_shift (h k : Euclidean d) (f : EuclideanLp d p) :
    translateLp (h + k) f = translateLp h (translateLp k f) := by
  apply Lp.ext
  filter_upwards [translateLp_ae (h + k) f, translateLp_ae h (translateLp k f),
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae (translateLp_ae k f)]
    with x h₁ h₂ h₃
  rw [h₁, h₂]
  exact (by simpa only [Function.comp_apply, add_assoc] using h₃.symm)

private theorem translateLp_enorm (h : Euclidean d) (f : EuclideanLp d p) :
    ‖translateLp h f‖ₑ = ‖f‖ₑ := by
  rw [Lp.enorm_def, Lp.enorm_def]
  exact f.1.eLpNorm_compMeasurePreserving (measurePreserving_add_right volume h)

omit [Fact (1 ≤ p)] in
private theorem translateLp_sub (h : Euclidean d) (f g : EuclideanLp d p) :
    translateLp h (f - g) = translateLp h f - translateLp h g :=
  map_sub (Lp.compMeasurePreserving _ (measurePreserving_add_right volume h)) f g

private theorem translationDifference_nsmul_le (f : EuclideanLp d p) (n : ℕ)
    (h : Euclidean d) :
    ‖translateLp (n • h) f - f‖ₑ ≤ (n : ℝ≥0∞) * ‖translateLp h f - f‖ₑ := by
  induction n with
  | zero => simp [translateLp_zero_shift]
  | succ n ih =>
    rw [succ_nsmul, translateLp_add_shift, Nat.cast_succ, add_mul, one_mul]
    calc
      _ = ‖(translateLp (n • h) (translateLp h f) - translateLp (n • h) f) +
          (translateLp (n • h) f - f)‖ₑ := by rw [sub_add_sub_cancel]
      _ ≤ ‖translateLp (n • h) (translateLp h f) - translateLp (n • h) f‖ₑ +
          ‖translateLp (n • h) f - f‖ₑ := enorm_add_le _ _
      _ ≤ (n : ℝ≥0∞) * ‖translateLp h f - f‖ₑ + ‖translateLp h f - f‖ₑ := by
        rw [← translateLp_sub, translateLp_enorm, add_comm]
        exact add_le_add_left ih _

private theorem translationDifference_scaled_le (f : EuclideanLp d p)
    {t : ℝ} (ht : 0 ≤ t) (y : Euclidean d) :
    ‖translateLp (-(t • y)) f - f‖ₑ ≤
      ENNReal.ofReal (1 + ‖y‖) * translationModulus f t := by
  by_cases hy : y = 0
  · simp [hy, translateLp_zero_shift]
  let n := ⌈‖y‖⌉₊
  have hn : ‖y‖ ≤ (n : ℝ) := Nat.le_ceil _
  have hnpos : 0 < (n : ℝ) := (norm_pos_iff.mpr hy).trans_le hn
  let h := ((n : ℝ)⁻¹ * t) • (-y)
  have hh : ‖h‖ ≤ t := by
    rw [show h = ((n : ℝ)⁻¹ * t) • (-y) from rfl, norm_smul, norm_neg,
      Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hnpos.le) ht)]
    calc
      _ ≤ ((n : ℝ)⁻¹ * t) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hn (mul_nonneg (inv_nonneg.mpr hnpos.le) ht)
      _ = t := by field_simp
  have he : n • h = -(t • y) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, show h = ((n : ℝ)⁻¹ * t) • (-y) from rfl,
      smul_smul, ← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul, smul_neg]
  have hmod : ‖translateLp h f - f‖ₑ ≤ translationModulus f t :=
    le_iSup_of_le h (le_iSup (fun _ : ‖h‖ ≤ t => ‖translateLp h f - f‖ₑ) hh)
  have hcast : (n : ℝ≥0∞) ≤ ENNReal.ofReal (1 + ‖y‖) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal ((Nat.ceil_lt_add_one (norm_nonneg y)).le.trans_eq (add_comm _ _))
  rw [← he]
  exact (translationDifference_nsmul_le f n h).trans (mul_le_mul' hcast hmod)

private theorem eLpNorm_translationDifference (f : EuclideanLp d p) (h : Euclidean d) :
    eLpNorm (fun x => f (x + h) - f x) p volume = ‖translateLp h f - f‖ₑ := by
  rw [Lp.enorm_def]
  apply eLpNorm_congr_ae
  filter_upwards [Lp.coeFn_sub (translateLp h f) f, translateLp_ae h f] with x hsub hx
  simpa only [Pi.sub_apply, hx] using hsub.symm

private theorem eLpNorm_integral_le_of_slice_bound (F : Euclidean d × Euclidean d → ℂ)
    (hF : Measurable F) (g : Euclidean d → ℝ≥0∞) (hg : Measurable g)
    (hfin : (∫⁻ y, g y ∂volume) < ∞)
    (hbound : ∀ y, eLpNorm (fun x => F (x, y)) p volume ≤ g y) :
    eLpNorm (fun x => ∫ y, F (x, y) ∂volume) p volume ≤ ∫⁻ y, g y ∂volume := by
  by_cases hp : p = ∞
  · subst p
    have hslice : ∀ y, ∀ᵐ x ∂volume, ‖F (x, y)‖ₑ ≤ g y := by
      intro y
      have hb := hbound y
      have hs : Measurable (fun x => F (x, y)) := hF.comp measurable_prodMk_right
      rw [eLpNorm_exponent_top hs.aestronglyMeasurable] at hb
      exact (ae_le_eLpNormEssSup (f := fun x => F (x, y))).mono fun x hx => hx.trans hb
    have hswap : ∀ᵐ x ∂volume, ∀ᵐ y ∂volume, ‖F (x, y)‖ₑ ≤ g y :=
      (Measure.ae_ae_comm (μ := volume) (ν := volume) (p := fun x y => ‖F (x, y)‖ₑ ≤ g y)
        (measurableSet_le hF.enorm (hg.comp measurable_snd))).mpr (Eventually.of_forall hslice)
    rw [eLpNorm_exponent_top hF.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_enorm_bound (hswap.mono fun x hx =>
      (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae hx))
  · have hb := lintegral_mono (μ := volume) hbound
    exact (ExpandedFA.Distributions.minkowski_integral_eLpNorm volume volume p
      (Fact.out : 1 ≤ p) hp F hF (hb.trans_lt hfin)).2.trans hb


private theorem dyadicPieceFun_succ_eq_scaled_difference (χ : DyadicCutoff d)
    (k : ℕ) (f : EuclideanLp d p) (x : Euclidean d) :
    dyadicPieceFun χ (k + 1) (regularLp f) x =
      ∫ y, baseDyadicKernel χ y * (f (x - dyadicRadius (k + 1) • y) - f x) ∂volume := by
  let a : ℝ := (2 : ℝ) ^ (k + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : dyadicRadius (k + 1) = a⁻¹ := by simp [dyadicRadius, Specs.AN06.FunctionSpaces.dyadicRadius, a, inv_pow]
  obtain ⟨hi, he⟩ := dyadicPieceFun_regularLp_convolution χ (k + 1) f x
  change Integrable (fun y => dyadicKernel χ (k + 1) y * f (x - y)) volume at hi
  have hc : Integrable (fun y => dyadicKernel χ (k + 1) y * f x) volume :=
    (dyadicKernel χ (k + 1)).integrable.mul_const _
  let g : Euclidean d → ℂ := fun y => baseDyadicKernel χ y * (f (x - a⁻¹ • y) - f x)
  have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure (Euclidean d)) g a
    (hR := ha.le)
  have hdim : Module.finrank ℝ (Euclidean d) = d := by
    simp [Euclidean, Specs.AN06.Fourier.Euclidean]
  rw [hdim] at hscale
  rw [hr, he]
  change (∫ y, dyadicKernel χ (k + 1) y * f (x - y) ∂volume) = ∫ y, g y ∂volume
  calc
    _ = ∫ y, dyadicKernel χ (k + 1) y * (f (x - y) - f x) ∂volume := by
      simp_rw [mul_sub]
      rw [integral_sub hi hc, integral_mul_const, integral_dyadicKernel_succ, zero_mul, sub_zero]
    _ = (2 : ℂ) ^ ((k + 1) * d) * ∫ y, g (a • y) ∂volume := by
      rw [← integral_const_mul]
      congr 1
      funext y
      rw [dyadicKernel_succ, mul_assoc]
      simp only [g, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, a]
    _ = _ := by
      have hpow : (2 : ℂ) ^ ((k + 1) * d) = ((a ^ d : ℝ) : ℂ) := by
        simp [a, pow_mul]
      rw [hscale, hpow, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), Complex.ofReal_one, one_mul]

private def kernelMoment (χ : DyadicCutoff d) : ℝ≥0∞ :=
  ∫⁻ y, ‖baseDyadicKernel χ y‖ₑ * ENNReal.ofReal (1 + ‖y‖) ∂volume

private theorem kernelMoment_lt_top (χ : DyadicCutoff d) : kernelMoment χ < ∞ := by
  let K := baseDyadicKernel χ
  have hi : Integrable (fun y => ‖K y‖ * (1 + ‖y‖)) volume := by
    have hm : Integrable (fun y => ‖K y‖ * ‖y‖) volume := by
      simpa only [pow_one, mul_comm] using K.integrable_pow_mul volume 1
    refine (K.integrable.norm.add hm).congr (Eventually.of_forall fun y => ?_)
    change ‖K y‖ + ‖K y‖ * ‖y‖ = ‖K y‖ * (1 + ‖y‖)
    rw [mul_add, mul_one]
  have hb := hasFiniteIntegral_iff_enorm.mp hi.2
  change (∫⁻ y, ‖K y‖ₑ * ENNReal.ofReal (1 + ‖y‖) ∂volume) < ∞
  convert hb using 1
  apply lintegral_congr
  intro y
  rw [enorm_mul, Real.enorm_of_nonneg (norm_nonneg (K y)), ofReal_norm,
    Real.enorm_of_nonneg (by positivity : 0 ≤ 1 + ‖y‖)]

private def kernelDifference (K : AN06.Fourier.Schwartz d) (t : ℝ)
    (f : EuclideanLp d p) (z : Euclidean d × Euclidean d) : ℂ :=
  K z.2 * (f (z.1 - t • z.2) - f z.1)

omit [Fact (1 ≤ p)] in
private theorem measurable_kernelDifference (K : AN06.Fourier.Schwartz d) (t : ℝ)
    (f : EuclideanLp d p) : Measurable (kernelDifference K t f) := by
  have hf : Measurable (f : Euclidean d → ℂ) := (Lp.stronglyMeasurable f).measurable
  have hsub : Continuous (fun z : Euclidean d × Euclidean d => z.1 - t • z.2) :=
    continuous_fst.sub (continuous_snd.const_smul t)
  have hK : Measurable (fun z : Euclidean d × Euclidean d => K z.2) :=
    K.continuous.measurable.comp measurable_snd
  have hshift : Measurable (fun z : Euclidean d × Euclidean d => f (z.1 - t • z.2)) :=
    hf.comp hsub.measurable
  have hbase : Measurable (fun z : Euclidean d × Euclidean d => f z.1) :=
    hf.comp measurable_fst
  exact hK.mul (hshift.sub hbase)

private def kernelWeight (K : AN06.Fourier.Schwartz d) (y : Euclidean d) : ℝ≥0∞ :=
  ‖K y‖ₑ * ENNReal.ofReal (1 + ‖y‖)

private theorem measurable_kernelWeight (K : AN06.Fourier.Schwartz d) :
    Measurable (kernelWeight K) :=
  K.continuous.measurable.enorm.mul (measurable_const.add measurable_norm).ennreal_ofReal

private theorem eLpNorm_kernelDifference_slice_le (K : AN06.Fourier.Schwartz d)
    {t : ℝ} (ht : 0 ≤ t) (f : EuclideanLp d p) (y : Euclidean d) :
    eLpNorm (fun x => kernelDifference K t f (x, y)) p volume ≤
      kernelWeight K y * translationModulus f t := by
  change eLpNorm (K y • (fun x => f (x - t • y) - f x)) p volume ≤ _
  rw [eLpNorm_const_smul]
  have hd : eLpNorm (fun x => f (x - t • y) - f x) p volume ≤
      ENNReal.ofReal (1 + ‖y‖) * translationModulus f t := by
    simpa only [sub_eq_add_neg] using (eLpNorm_translationDifference f (-(t • y))).le.trans
      (translationDifference_scaled_le f ht y)
  rw [kernelWeight, mul_assoc]
  exact mul_le_mul_right hd ‖K y‖ₑ

private theorem dyadicPieceFun_succ_eLpNorm_le (χ : DyadicCutoff d) (k : ℕ)
    (f : EuclideanLp d p) :
    eLpNorm (dyadicPieceFun χ (k + 1) (regularLp f)) p volume ≤
      kernelMoment χ * translationModulus f (dyadicRadius (k + 1)) := by
  let t := dyadicRadius (k + 1)
  have ht : 0 ≤ t := by
    change 0 ≤ (2 : ℝ)⁻¹ ^ (k + 1)
    positivity
  let K := baseDyadicKernel χ
  let M := translationModulus f t
  have hM : M < ∞ :=
    (translationModulus_le f t).trans_lt
      (ENNReal.mul_lt_top (by simp : (2 : ℝ≥0∞) < ∞) (enorm_lt_top (x := f)))
  have he : dyadicPieceFun χ (k + 1) (regularLp f) =
      fun x => ∫ y, kernelDifference K t f (x, y) ∂volume :=
    funext (dyadicPieceFun_succ_eq_scaled_difference χ k f)
  have hm := measurable_kernelWeight K
  have hmass : (∫⁻ y, kernelWeight K y * M ∂volume) = kernelMoment χ * M :=
    lintegral_mul_const M hm
  have hfin : (∫⁻ y, kernelWeight K y * M ∂volume) < ∞ :=
    hmass.trans_lt (ENNReal.mul_lt_top (kernelMoment_lt_top χ) hM)
  rw [he]
  exact (eLpNorm_integral_le_of_slice_bound (kernelDifference K t f)
    (measurable_kernelDifference K t f) _ (hm.mul measurable_const) hfin
    (eLpNorm_kernelDifference_slice_le K ht f)).trans_eq hmass

private theorem dyadicPieceFun_zero_eLpNorm_le (hd : 0 < d) (χ : DyadicCutoff d)
    (f : EuclideanLp d p) :
    eLpNorm (dyadicPieceFun χ 0 (regularLp f)) p volume ≤
      eLpNorm (dyadicKernel χ 0) 1 volume * ‖f‖ₑ := by
  have he : dyadicPieceFun χ 0 (regularLp f) =
      AN06.Convolution.convolution (dyadicKernel χ 0 : Euclidean d → ℂ) (f : Euclidean d → ℂ) :=
    funext fun x => (dyadicPieceFun_regularLp_convolution χ 0 f x).2
  rw [he, Lp.enorm_def]
  exact (AN06.Convolution.young hd 1 p p le_rfl Fact.out Fact.out (by simp)
    _ _ ((dyadicKernel χ 0).memLp 1) (Lp.memLp f)).2.2

private theorem besovNorm_le_dyadicDifferenceNorm (hd : 0 < d) (χ : DyadicCutoff d)
    (s : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧ ∀ f : EuclideanLp d p,
      besovNorm χ s p q (regularLp f) ≤ C * dyadicDifferenceNorm s q f := by
  let L := eLpNorm (dyadicKernel χ 0) 1 volume
  let H := kernelMoment χ
  let C := 1 + L + H
  have hL : L ≤ C := by
    dsimp [C]
    exact le_add_self.trans le_self_add
  have hH : H ≤ C := le_add_self
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_self_add.trans le_self_add),
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨by simp,
      ((dyadicKernel χ 0).memLp 1).eLpNorm_lt_top⟩, kernelMoment_lt_top χ⟩, ?_⟩
  intro f
  let a := besovSequence χ s p (regularLp f)
  let b := dyadicDifferenceSample s f
  have h₀ : a 0 ≤ C * ‖f‖ₑ := by
    have ha₀ : a 0 = eLpNorm (dyadicPieceFun χ 0 (regularLp f)) p volume := by
      change ENNReal.ofReal ((2 : ℝ) ^ ((0 : ℕ) * s)) * _ = _
      simp
    rw [ha₀]
    exact (dyadicPieceFun_zero_eLpNorm_le hd χ f).trans (mul_le_mul_left hL _)
  have h₁ (k : ℕ) : a (k + 1) ≤ C * b (k + 1) := by
    rw [show b (k + 1) = _ from dyadicDifferenceSample_eq s f (k + 1)]
    change ENNReal.ofReal ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * s)) * _ ≤ _
    rw [mul_left_comm C]
    exact mul_le_mul_right ((dyadicPieceFun_succ_eLpNorm_le χ k f).trans
      (mul_le_mul_left hH _)) _
  by_cases hq : q = ∞
  · subst q
    rw [besovNorm_top]
    change (⨆ j, a j) ≤ C * (‖f‖ₑ + if (∞ : ℝ≥0∞) = ∞ then ⨆ k, b k else _)
    refine iSup_le fun j => ?_
    cases j with
    | zero => exact h₀.trans (mul_le_mul_right le_self_add C)
    | succ k => exact (h₁ k).trans (mul_le_mul_right ((le_iSup b (k + 1)).trans le_add_self) C)
  · have hq' : q < ∞ := lt_top_iff_ne_top.mpr hq
    have hqR : 1 ≤ q.toReal := by
      simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hq).mpr (Fact.out : 1 ≤ q)
    have hr : 0 < q.toReal := zero_lt_one.trans_le hqR
    have hinv : q.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hqR
    rw [besovNorm_finite χ s p q hq', one_div, dyadicDifferenceNorm,
      Specs.AN06.FunctionSpaces.dyadicDifferenceNorm, ite_eq_right hq]
    change (∑' j, a j ^ q.toReal) ^ q.toReal⁻¹ ≤
      C * (‖f‖ₑ + (∑' j, b j ^ q.toReal) ^ q.toReal⁻¹)
    have htail : (∑' k, (b (k + 1)) ^ q.toReal) ≤ ∑' j, b j ^ q.toReal := by
      rw [tsum_eq_zero_add' (f := fun j => b j ^ q.toReal) ENNReal.summable]
      exact le_add_self
    have hsum : (∑' j, a j ^ q.toReal) ≤
        (C * ‖f‖ₑ) ^ q.toReal + C ^ q.toReal * (∑' j, b j ^ q.toReal) := by
      rw [tsum_eq_zero_add' (f := fun j => a j ^ q.toReal) ENNReal.summable]
      apply add_le_add (ENNReal.rpow_le_rpow h₀ hr.le)
      calc
        _ ≤ ∑' k, (C * b (k + 1)) ^ q.toReal :=
          ENNReal.tsum_le_tsum fun k => ENNReal.rpow_le_rpow (h₁ k) hr.le
        _ = C ^ q.toReal * (∑' k, (b (k + 1)) ^ q.toReal) := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.tsum_mul_left]
        _ ≤ _ := mul_le_mul_right htail _
    calc
      _ ≤ ((C * ‖f‖ₑ) ^ q.toReal + C ^ q.toReal * (∑' j, b j ^ q.toReal)) ^
          q.toReal⁻¹ := ENNReal.rpow_le_rpow hsum (inv_nonneg.mpr hr.le)
      _ ≤ ((C * ‖f‖ₑ) ^ q.toReal) ^ q.toReal⁻¹ +
          (C ^ q.toReal * (∑' j, b j ^ q.toReal)) ^ q.toReal⁻¹ :=
        ENNReal.rpow_add_le_add_rpow _ _ (inv_nonneg.mpr hr.le) hinv
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hr.le),
          ENNReal.rpow_rpow_inv hr.ne', ENNReal.rpow_rpow_inv hr.ne', mul_add]

/-- The first-difference expression bounds the Besov norm of every regular
(L^p) input, with the supremum cases included. -/
theorem besovNorm_le_continuousDifferenceNorm :
    Specs.AN06.FunctionSpaces.besovNormLeContinuousDifferenceNormType := by
  intro d hd χ s hs hs' p q hp hq
  obtain ⟨C, hC, hCfin, hbesov⟩ := besovNorm_le_dyadicDifferenceNorm (p := p) hd χ s q
  obtain ⟨D, hD, hDfin, hdiff⟩ := continuous_dyadic_differenceNorm s q hs hs' hq.out
  refine ⟨C * D, ENNReal.mul_pos hC.ne' (zero_lt_one.trans_le hD).ne',
    ENNReal.mul_lt_top hCfin hDfin, fun f => ?_⟩
  calc
    _ ≤ C * dyadicDifferenceNorm s q f := hbesov f
    _ ≤ C * (D * continuousDifferenceNorm s q f) :=
      mul_le_mul_right (hdiff hp.out f).2 C
    _ = _ := (mul_assoc _ _ _).symm

end

end AN06.FunctionSpaces

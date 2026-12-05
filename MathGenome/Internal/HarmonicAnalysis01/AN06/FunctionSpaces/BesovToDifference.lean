import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.SmoothPieces
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.Resolution
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.DifferenceNorm
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Young
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.BesovToDifference
import Mathlib.MeasureTheory.Function.LpSeminorm.Count

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace AN06.FunctionSpaces

open AN06.Fourier

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {d : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

private def dyadicWeight (s : ℝ) (j : ℕ) : ℝ := (2 : ℝ) ^ ((j : ℝ) * s)

private theorem dyadicWeight_pos (s : ℝ) (j : ℕ) : 0 < dyadicWeight s j := by
  unfold dyadicWeight
  positivity

private theorem dyadicWeight_neg (s : ℝ) (j : ℕ) :
    dyadicWeight (-s) j = (dyadicWeight s j)⁻¹ := by
  simp [dyadicWeight, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

private theorem dyadicWeight_eq_pow (s : ℝ) (j : ℕ) :
    dyadicWeight s j = ((2 : ℝ) ^ s) ^ j := by
  rw [dyadicWeight, mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast]

private theorem summable_dyadicWeight {s : ℝ} (hs : s < 0) :
    Summable (dyadicWeight s) := by
  change Summable (fun j => dyadicWeight s j)
  simp_rw [dyadicWeight_eq_pow]
  exact summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) hs)

private theorem eLpNorm_dyadicPiece_le (χ : DyadicCutoff d) (s : ℝ)
    (u : Tempered.Distribution d) (j : ℕ) :
    eLpNorm (dyadicPieceFun χ j u) p volume ≤
      ENNReal.ofReal (dyadicWeight (-s) j) * besovNorm χ s p q u := by
  have hq : q ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne'
  have h := enorm_le_eLpNorm_count (besovSequence χ s p u) j hq
  change ENNReal.ofReal (dyadicWeight s j) * _ ≤ besovNorm χ s p q u at h
  have he : ENNReal.ofReal (dyadicWeight (-s) j) *
      ENNReal.ofReal (dyadicWeight s j) = 1 := by
    rw [← ENNReal.ofReal_mul (dyadicWeight_pos _ _).le, dyadicWeight_neg,
      inv_mul_cancel₀ (dyadicWeight_pos _ _).ne', ENNReal.ofReal_one]
  simpa only [← mul_assoc, he, one_mul] using
    mul_le_mul_right h (a := ENNReal.ofReal (dyadicWeight (-s) j))

private theorem regular_dyadic_reconstruction (χ : DyadicCutoff d) {s : ℝ}
    (hs : 0 < s) (u : Tempered.Distribution d) (hu : besovNorm χ s p q u < ∞) :
    ∃ g : ℕ → EuclideanLp d p, Summable (fun j => ‖g j‖) ∧
      (∀ j, Tempered.regularLp (g j) = dyadicPiece χ j u) ∧
      (∀ j, besovSequence χ s p u j = ENNReal.ofReal (dyadicWeight s j) * ‖g j‖ₑ) ∧
      Tempered.regularLp (∑' j, g j) = u ∧
      ‖∑' j, g j‖ₑ ≤ ENNReal.ofReal (∑' j, dyadicWeight (-s) j) * besovNorm χ s p q u := by
  let m (j : ℕ) : MemLp (dyadicPieceFun χ j u) p volume := by
    exact (eLpNorm_dyadicPiece_le χ s (p := p) u j).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu)
  let g (j : ℕ) : EuclideanLp d p := (m j).toLp _
  have hnorm (j : ℕ) : ‖g j‖ₑ = eLpNorm (dyadicPieceFun χ j u) p volume := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (m j).coeFn_toLp]
  have hg (j : ℕ) : Tempered.regularLp (g j) = dyadicPiece χ j u := by
    rw [← regularFunction_dyadicPieceFun χ j u (dyadicPieceFun_temperate χ j u)]
    apply DFunLike.ext
    intro φ
    rw [Tempered.regularLp_apply, Tempered.regularFunction_apply]
    exact integral_congr_ae ((m j).coeFn_toLp.mono fun x hx => congrArg (φ x * ·) hx)
  have hle (j : ℕ) : ‖g j‖ ≤ dyadicWeight (-s) j * (besovNorm χ s p q u).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu.ne)
      ((hnorm j).trans_le (eLpNorm_dyadicPiece_le χ s (p := p) u j))
    simpa only [toReal_enorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (dyadicWeight_pos _ _).le] using h
  have hw := summable_dyadicWeight (neg_neg_of_pos hs)
  have hgs : Summable (fun j => ‖g j‖) :=
    (hw.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hsum : Summable g := hgs.of_norm
  refine ⟨g, hgs, hg, fun j => ?_, ?_, ?_⟩
  · simp only [hnorm]
    rfl
  · have h := (Tempered.regularLp (d := d) (p := p)).continuous.continuousAt.tendsto.comp
      (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    have h' := sum_dyadicPiece_tendsto χ u
    change Tendsto (fun J : ℕ => Tempered.regularLp (∑ j ∈ Finset.range (J + 1), g j))
      atTop (𝓝 (Tempered.regularLp (∑' j, g j))) at h
    simp only [map_sum, hg] at h
    exact tendsto_nhds_unique h h'
  · rw [← ofReal_norm]
    apply (ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hgs)).trans
    have hsumle := hgs.tsum_le_tsum hle (hw.mul_right _)
    rw [hw.tsum_mul_right] at hsumle
    exact (ENNReal.ofReal_le_ofReal hsumle).trans_eq (by
      rw [ENNReal.ofReal_mul (tsum_nonneg (fun _ => (dyadicWeight_pos _ _).le)),
        ENNReal.ofReal_toReal hu.ne])

private theorem cutoff_reproduces (χ : DyadicCutoff d) (j : ℕ)
    (u : Tempered.Distribution d) :
    ∑ i ∈ Finset.range (j + 2), dyadicPiece χ i (dyadicPiece χ j u) =
      dyadicPiece χ j u := by
  rw [show j + 2 = (j + 1) + 1 by omega, sum_dyadicPiece_eq_multiplier]
  let m : Euclidean d → ℂ := fun ξ => (dyadicSymbol χ j ξ : ℂ)
  let n : Euclidean d → ℂ := fun ξ => (χ (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) : ℂ)
  change Tempered.multiplier n (Tempered.multiplier m u) = Tempered.multiplier m u
  have hn : n.HasTemperateGrowth := by
    change (fun ξ : Euclidean d => (dyadicSymbol χ 0 (((2 : ℝ) ^ (j + 1))⁻¹ • ξ) : ℂ)).HasTemperateGrowth
    exact (dyadicSymbol_temperate χ 0).comp (by fun_prop)
  have hm : m.HasTemperateGrowth := dyadicSymbol_temperate χ j
  calc
    Tempered.multiplier n (Tempered.multiplier m u) = Tempered.multiplier (m * n) u :=
      TemperedDistribution.fourierMultiplierCLM_fourierMultiplierCLM_apply hm hn u
    _ = Tempered.multiplier m u := ?_
  congr 2
  funext ξ
  change m ξ * n ξ = m ξ
  by_cases hξ : dyadicSymbol χ j ξ = 0
  · simp [m, hξ]
  suffices hnξ : n ξ = 1 by simp [hnξ]
  have hb : ‖ξ‖ ≤ (2 : ℝ) ^ (j + 1) := by
    cases j with
    | zero =>
      by_contra! h
      exact hξ (χ.eq_zero ξ (by simpa using h.le))
    | succ k =>
      exact (dyadicSymbol_support_succ χ k (subset_closure hξ)).2
  dsimp [n]
  rw [χ.eq_one _ ?_, Complex.ofReal_one]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← div_eq_inv_mul]
  exact (div_le_one (by positivity)).2 hb

private def translationDifference (h : Euclidean d) :
    EuclideanLp d p →L[ℂ] EuclideanLp d p :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun x : Euclidean d => x + h)
      (measurePreserving_add_right volume h)).toContinuousLinearMap - ContinuousLinearMap.id ℂ _

private theorem translationDifference_apply (h : Euclidean d) (f : EuclideanLp d p) :
    translationDifference h f = translateLp h f - f := rfl

private theorem convolution_difference_le (hd : 0 < d) (K : Schwartz d)
    (f c : EuclideanLp d p)
    (hc : (c : Euclidean d → ℂ) =ᵐ[volume] Convolution.convolution K f)
    (h : Euclidean d) :
    ‖translationDifference h c‖ₑ ≤
      eLpNorm (fun y => K (y + h) - K y) 1 volume * ‖f‖ₑ := by
  let μ : Measure (Euclidean d) := volume
  let T := measurePreserving_add_right μ h
  let K' : Euclidean d → ℂ := fun y => K (y + h) - K y
  have hk : Integrable (K : Euclidean d → ℂ) μ := K.integrable
  have hkt : Integrable (fun y => K (y + h)) μ :=
    (T.integrable_comp hk.aestronglyMeasurable).2 hk
  obtain ⟨_, hmem, hnorm⟩ := Convolution.young hd 1 p p le_rfl Fact.out Fact.out
    (by simp) K' f ((memLp_one_iff_integrable).2 (hkt.sub hk)) (Lp.memLp f)
  rw [Lp.enorm_def]
  refine le_trans ?_ (Lp.enorm_def f ▸ hnorm)
  apply le_of_eq
  apply eLpNorm_congr_ae
  rw [translationDifference_apply]
  filter_upwards [Lp.coeFn_sub (translateLp h c) c, translateLp_ae h c, hc,
    T.quasiMeasurePreserving.ae hc] with x hsub ht hx hx'
  rw [hsub, Pi.sub_apply, ht, hx]
  change c (x + h) = Convolution.convolution K f (x + h) at hx'
  rw [hx']
  let r := (1 - p⁻¹)⁻¹
  let : ENNReal.HolderConjugate p r :=
    ENNReal.HolderConjugate.inv_one_sub_inv' (Fact.out : 1 ≤ p)
  have hm := (Lp.memLp f).comp_measurePreserving (μ.measurePreserving_sub_left x)
  have h₀ : Integrable (fun y => K y * f (x - y)) μ :=
    (K.memLp r).integrable_mul hm
  have h₁ : Integrable (fun y => K (y + h) * f (x - y)) μ :=
    ((K.memLp r).comp_measurePreserving T).integrable_mul hm
  change (∫ y, K y * f (x + h - y) ∂μ) - (∫ y, K y * f (x - y) ∂μ) =
    ∫ y, K' y * f (x - y) ∂μ
  rw [← integral_add_right_eq_self (fun y => K y * f (x + h - y)) h]
  simp only [show ∀ y : Euclidean d, x + h - (y + h) = x - y from fun y => by abel]
  rw [← integral_sub h₁ h₀]
  congr 1
  funext y
  exact (sub_mul _ _ _).symm

private theorem integrable_schwartz_sub_shift (K : Schwartz d) (h : Euclidean d) :
    Integrable (fun y => K (y + h) - K y) volume := by
  have hk : Integrable (K : Euclidean d → ℂ) volume := K.integrable
  exact ((measurePreserving_add_right volume h).integrable_comp hk.aestronglyMeasurable
    |>.2 hk).sub hk

private theorem schwartz_shift_bound (K : Schwartz d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : Euclidean d,
      (∫ y, ‖K (y + h) - K y‖ ∂volume) ≤ C * ‖h‖ := by
  let μ : Measure (Euclidean d) := volume
  let N := μ.integrablePower
  let A : ℝ := 2 ^ N * (Finset.Iic (N, 1)).sup
    (fun m => SchwartzMap.seminorm ℂ m.1 m.2) K
  let w : Euclidean d → ℝ := fun y => (1 + ‖y‖) ^ (- (N : ℝ))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hw : Integrable w μ := Measure.integrable_pow_neg_integrablePower μ
  have hw_nonneg (y : Euclidean d) : 0 ≤ w y := by dsimp [w]; positivity
  let B : ℝ := 2 ^ N * A * ∫ y, w y ∂μ
  have hB : 0 ≤ B :=
    mul_nonneg (mul_nonneg (by positivity) hA) (integral_nonneg hw_nonneg)
  let D := 2 * ∫ y, ‖K y‖ ∂μ
  have hD : 0 ≤ D := mul_nonneg (by norm_num) (integral_nonneg (fun _ => norm_nonneg _))
  refine ⟨B + D, add_nonneg hB hD, fun h => ?_⟩
  have hdiff := integrable_schwartz_sub_shift K h
  by_cases hh : ‖h‖ ≤ 1
  · have hpoint (y : Euclidean d) :
        ‖K (y + h) - K y‖ ≤ (2 ^ N * A * w y) * ‖h‖ := by
      have hderiv (z : Euclidean d) (hz : z ∈ Metric.closedBall y 1) :
          ‖fderiv ℝ (K : Euclidean d → ℂ) z‖ ≤ 2 ^ N * A * w y := by
        have hnorm := norm_add_le z (y - z)
        rw [show z + (y - z) = y by abel, norm_sub_rev] at hnorm
        have hz' : ‖z - y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        have hpow : (1 + ‖y‖) ^ N ≤ (2 * (1 + ‖z‖)) ^ N :=
          pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg z]) _
        have hbound : (1 + ‖z‖) ^ N * ‖fderiv ℝ (K : Euclidean d → ℂ) z‖ ≤ A := by
          simpa only [A, norm_iteratedFDeriv_one] using
            (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, 1))
              (k := N) (n := 1) le_rfl le_rfl K z)
        have hprod : (1 + ‖y‖) ^ N * ‖fderiv ℝ (K : Euclidean d → ℂ) z‖ ≤ 2 ^ N * A := by
          calc
            _ ≤ (2 * (1 + ‖z‖)) ^ N * ‖fderiv ℝ (K : Euclidean d → ℂ) z‖ :=
              mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
            _ = 2 ^ N * ((1 + ‖z‖) ^ N * ‖fderiv ℝ (K : Euclidean d → ℂ) z‖) := by rw [mul_pow, mul_assoc]
            _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)
        rw [show w y = ((1 + ‖y‖) ^ N)⁻¹ by
          change (1 + ‖y‖) ^ (- (N : ℝ)) = _
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast],
          ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
        exact hprod
      have hstart : y ∈ Metric.closedBall y 1 := Metric.mem_closedBall_self zero_le_one
      have hend : y + h ∈ Metric.closedBall y 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] using hh
      simpa only [add_sub_cancel_left] using
        (convex_closedBall y 1).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => K.differentiable.differentiableAt) hderiv hstart hend
    calc
      _ ≤ ∫ y, (2 ^ N * A * w y) * ‖h‖ ∂μ :=
        integral_mono hdiff.norm ((hw.const_mul _).mul_const _) hpoint
      _ = B * ‖h‖ := by rw [integral_mul_const, integral_const_mul]
      _ ≤ (B + D) * ‖h‖ := by gcongr; exact le_add_of_nonneg_right hD
  · have hi : Integrable (fun y => ‖K y‖) μ := K.integrable.norm
    have hit : Integrable (fun y => ‖K (y + h)‖) μ :=
      ((measurePreserving_add_right μ h).integrable_comp hi.aestronglyMeasurable).2 hi
    calc
      _ ≤ ∫ y, ‖K (y + h)‖ + ‖K y‖ ∂μ :=
        integral_mono hdiff.norm (hit.add hi) (fun y => norm_sub_le _ _)
      _ = D := by
        rw [integral_add hit hi, integral_add_right_eq_self (fun y => ‖K y‖) h]
        simp only [D, two_mul]
      _ ≤ (B + D) * ‖h‖ := by
        calc
          D ≤ B + D := le_add_of_nonneg_left hB
          _ ≤ (B + D) * ‖h‖ := le_mul_of_one_le_right (add_nonneg hB hD) (le_of_not_ge hh)

private theorem dyadicKernel_shift_bound (χ : DyadicCutoff d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ℕ) (h : Euclidean d),
      eLpNorm (fun y => dyadicKernel χ i (y + h) - dyadicKernel χ i y) 1 volume ≤
        ENNReal.ofReal (C * (2 : ℝ) ^ i * ‖h‖) := by
  obtain ⟨C₀, hC₀, h₀⟩ := schwartz_shift_bound (dyadicKernel χ 0)
  obtain ⟨C₁, hC₁, h₁⟩ := schwartz_shift_bound (baseDyadicKernel χ)
  refine ⟨C₀ + C₁, add_nonneg hC₀ hC₁, fun i h => ?_⟩
  have hi := integrable_schwartz_sub_shift (dyadicKernel χ i) h
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hi]
  apply ENNReal.ofReal_le_ofReal
  cases i with
  | zero =>
    calc
      _ ≤ C₀ * ‖h‖ := h₀ h
      _ ≤ (C₀ + C₁) * (2 : ℝ) ^ 0 * ‖h‖ := by
        rw [pow_zero, mul_one]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₁) (norm_nonneg _)
  | succ k =>
    let a : ℝ := (2 : ℝ) ^ (k + 1)
    have ha : 0 < a := by dsimp [a]; positivity
    let ψ := baseDyadicKernel χ
    let G : Euclidean d → ℝ := fun y => ‖ψ (y + a • h) - ψ y‖
    have hscale (y : Euclidean d) :
        ‖dyadicKernel χ (k + 1) (y + h) - dyadicKernel χ (k + 1) y‖ =
          a ^ d * G (a • y) := by
      rw [dyadicKernel_succ, dyadicKernel_succ, ← mul_sub, norm_mul,
        show (2 : ℂ) ^ ((k + 1) * d) = (a : ℂ) ^ d by simp [a, pow_mul],
        norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le, smul_add]
    simp_rw [hscale, integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg volume G a (hR := ha.le)]
    simp only [Euclidean, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_mul]
    calc
      _ ≤ C₁ * ‖a • h‖ := h₁ _
      _ ≤ (C₀ + C₁) * a * ‖h‖ := by
        rw [norm_smul, Real.norm_of_nonneg ha.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) ha.le) (norm_nonneg _)

private theorem enorm_translationDifference_le (h : Euclidean d) (f : EuclideanLp d p) :
    ‖translationDifference h f‖ₑ ≤ 2 * ‖f‖ₑ := by
  rw [translationDifference_apply]
  have ht : ‖translateLp h f‖ₑ = ‖f‖ₑ := by
    simp only [← ofReal_norm]
    exact congrArg ENNReal.ofReal (Lp.norm_compMeasurePreserving f
      (measurePreserving_add_right volume h))
  simpa only [ht, two_mul] using (enorm_sub_le (a := translateLp h f) (b := f))

private theorem dyadic_translation_bound (hd : 0 < d) (χ : DyadicCutoff d) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ (j : ℕ) (u : Tempered.Distribution d) (g : EuclideanLp d p),
        Tempered.regularLp g = dyadicPiece χ j u → ∀ h : Euclidean d,
        ‖translationDifference h g‖ₑ ≤
          C * ENNReal.ofReal (min 1 ((2 : ℝ) ^ j * ‖h‖)) * ‖g‖ₑ := by
  obtain ⟨A, hA, hK⟩ := dyadicKernel_shift_bound χ
  refine ⟨ENNReal.ofReal (2 + 4 * A), ENNReal.ofReal_pos.mpr (by linarith),
    ENNReal.ofReal_lt_top, fun j u g hg h => ?_⟩
  let k (i : ℕ) := dyadicKernel χ i
  have hm (i : ℕ) : MemLp (Convolution.convolution (k i) g) p volume :=
    (Convolution.young hd 1 p p le_rfl Fact.out Fact.out (by simp) (k i) g
      ((k i).memLp 1) (Lp.memLp g)).2.1
  let c (i : ℕ) : EuclideanLp d p := (hm i).toLp _
  have hc (i : ℕ) : (c i : Euclidean d → ℂ) =ᵐ[volume] Convolution.convolution (k i) g :=
    (hm i).coeFn_toLp
  have hreg (i : ℕ) : Tempered.regularLp (c i) = dyadicPiece χ i (Tempered.regularLp g) := by
    rw [← regularFunction_dyadicPieceFun χ i _ (dyadicPieceFun_temperate χ i _)]
    apply DFunLike.ext
    intro φ
    rw [Tempered.regularLp_apply, Tempered.regularFunction_apply]
    apply integral_congr_ae
    filter_upwards [hc i] with x hx
    rw [hx, (dyadicPieceFun_regularLp_convolution χ i g x).2]
  have hsum : (∑ i ∈ Finset.range (j + 2), c i) = g := by
    apply Tempered.regularLp_injective
    simp only [map_sum, hreg, hg, cutoff_reproduces]
  have hlarge := enorm_translationDifference_le h g
  have hsmall : ‖translationDifference h g‖ₑ ≤
      ENNReal.ofReal ((4 * A) * ((2 : ℝ) ^ j * ‖h‖)) * ‖g‖ₑ := by
    have hsum₂ : (∑ i ∈ Finset.range (j + 2), (2 : ℝ) ^ i) ≤ (4 : ℝ) * (2 : ℝ) ^ j := by
      have he := geom_sum_eq (show (2 : ℝ) ≠ 1 by norm_num) (j + 2)
      rw [he, pow_add]
      norm_num
      linarith
    calc
      ‖translationDifference h g‖ₑ
          = ‖∑ i ∈ Finset.range (j + 2), translationDifference h (c i)‖ₑ := by
              rw [← map_sum, hsum]
      _ ≤ ∑ i ∈ Finset.range (j + 2), ‖translationDifference h (c i)‖ₑ := enorm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range (j + 2), ENNReal.ofReal (A * (2 : ℝ) ^ i * ‖h‖) * ‖g‖ₑ :=
        Finset.sum_le_sum fun i _ =>
          (convolution_difference_le hd (k i) g (c i) (hc i) h).trans
            (mul_le_mul_left (hK i h) _)
      _ = ENNReal.ofReal (∑ i ∈ Finset.range (j + 2), A * (2 : ℝ) ^ i * ‖h‖) * ‖g‖ₑ := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      _ ≤ _ := by
        gcongr
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        calc
          A * (∑ i ∈ Finset.range (j + 2), (2 : ℝ) ^ i) * ‖h‖ ≤
              A * (4 * (2 : ℝ) ^ j) * ‖h‖ := by gcongr
          _ = _ := by ring
  by_cases hz : (2 : ℝ) ^ j * ‖h‖ ≤ 1
  · rw [min_eq_right hz, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 + 4 * A)]
    exact hsmall.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) _)
  · rw [min_eq_left (le_of_not_ge hz), ENNReal.ofReal_one, mul_one]
    refine hlarge.trans (mul_le_mul_left ?_ _)
    exact (show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num).trans_le
      (ENNReal.ofReal_le_ofReal (by linarith))

section Sequence

private abbrev sequenceNorm (q : ℝ≥0∞) (a : ℕ → ℝ≥0∞) :=
  eLpNorm a q Measure.count

private theorem sequenceNorm_top (a : ℕ → ℝ≥0∞) : sequenceNorm ∞ a = ⨆ k, a k := by
  change eLpNorm a ∞ Measure.count = _
  rw [eLpNorm_exponent_top StronglyMeasurable.of_discrete.aestronglyMeasurable,
    eLpNormEssSup_count]
  rfl

omit [Fact (1 ≤ q)] in
private theorem sequenceNorm_finite (hq : q ≠ 0) (hqt : q ≠ ∞) (a : ℕ → ℝ≥0∞) :
    sequenceNorm q a = (∑' k, a k ^ q.toReal) ^ (1 / q.toReal) := by
  change eLpNorm a q Measure.count = _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq hqt
    StronglyMeasurable.of_discrete.aestronglyMeasurable, lintegral_count]
  rfl

private def shiftRight (a : ℕ → ℝ≥0∞) (n k : ℕ) : ℝ≥0∞ :=
  if n ≤ k then a (k - n) else 0

private theorem sequenceNorm_shift_left (hq : q ≠ 0) (a : ℕ → ℝ≥0∞) (n : ℕ) :
    sequenceNorm q (fun k => a (k + n)) ≤ sequenceNorm q a := by
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [sequenceNorm_top, sequenceNorm_top]
    exact iSup_le fun k => le_iSup a (k + n)
  · rw [sequenceNorm_finite hq hqt, sequenceNorm_finite hq hqt]
    exact ENNReal.rpow_le_rpow
      (ENNReal.tsum_comp_le_tsum_of_injective (fun _ _ h => Nat.add_right_cancel h)
        (fun k => a k ^ q.toReal)) (by positivity)

private theorem sequenceNorm_shift_right (hq : q ≠ 0) (a : ℕ → ℝ≥0∞) (n : ℕ) :
    sequenceNorm q (shiftRight a n) ≤ sequenceNorm q a := by
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [sequenceNorm_top, sequenceNorm_top]
    apply iSup_le
    intro k
    by_cases h : n ≤ k
    · exact (ite_eq_left h).trans_le (le_iSup a (k - n))
    · simp [shiftRight, h]
  · rw [sequenceNorm_finite hq hqt, sequenceNorm_finite hq hqt]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    have hp : 0 < q.toReal := ENNReal.toReal_pos hq hqt
    have he (k : ℕ) : shiftRight a n (k + n) ^ q.toReal = a k ^ q.toReal := by
      simp [shiftRight]
    have hzero : (∑ k ∈ Finset.range n, shiftRight a n k ^ q.toReal) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [shiftRight, ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hk)), ENNReal.zero_rpow_of_pos hp]
    have h := Summable.sum_add_tsum_nat_add' (f := fun k => shiftRight a n k ^ q.toReal)
      (k := n) ENNReal.summable
    rw [hzero, zero_add] at h
    simpa only [he] using h.ge

private theorem sequenceNorm_sum_le (hq : 1 ≤ q) (v : ℕ → ℕ → ℝ≥0∞)
    (b : ℕ → ℝ≥0∞) (hv : ∀ n, sequenceNorm q (v n) ≤ b n) :
    sequenceNorm q (fun k => ∑' n, v n k) ≤ ∑' n, b n := by
  let V (N : ℕ) := ∑ n ∈ Finset.range N, v n
  have hlim (k : ℕ) :
      Tendsto (fun N => V N k) atTop (𝓝 (∑' n, v n k)) := by
    simpa only [V, Finset.sum_apply] using ENNReal.tendsto_nat_tsum (fun n => v n k)
  let B := ∑' n, b n
  have hB (N : ℕ) : sequenceNorm q (V N) ≤ B :=
    (eLpNorm_sum_le hq).trans ((Finset.sum_le_sum fun n _ => hv n).trans (ENNReal.sum_le_tsum _))
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  rcases eq_or_ne q ∞ with rfl | hqt
  · rw [sequenceNorm_top]
    exact iSup_le fun k =>
      le_of_tendsto' (hlim k) fun N => (le_iSup (V N) k).trans
        ((sequenceNorm_top (V N)).symm.trans_le (hB N))
  · have hr := ENNReal.toReal_pos hq0 hqt
    have hpow : (1 / q.toReal) * q.toReal = 1 := by field_simp
    have hV (N : ℕ) : (∑' k, V N k ^ q.toReal) ≤ B ^ q.toReal := by
      have h := ENNReal.rpow_le_rpow (hB N) hr.le
      rwa [sequenceNorm_finite hq0 hqt, ← ENNReal.rpow_mul, hpow, ENNReal.rpow_one] at h
    have hlim' (k : ℕ) : Tendsto (fun N => V N k ^ q.toReal) atTop
        (𝓝 ((∑' n, v n k) ^ q.toReal)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (hlim k)
    have hG : (∑' k, (∑' n, v n k) ^ q.toReal) ≤ B ^ q.toReal := by
      rw [ENNReal.tsum_eq_iSup_nat]
      exact iSup_le fun K =>
        le_of_tendsto' (tendsto_finsetSum (Finset.range K) (fun k _ => hlim' k)) fun N =>
          (ENNReal.sum_le_tsum (Finset.range K)).trans (hV N)
    rw [sequenceNorm_finite hq0 hqt]
    refine (ENNReal.rpow_le_rpow hG (by positivity)).trans_eq ?_
    rw [← ENNReal.rpow_mul, mul_comm q.toReal, hpow, ENNReal.rpow_one]

private theorem sequenceNorm_weighted_shifts_le (hq : 1 ≤ q) (a w : ℕ → ℝ≥0∞) :
    sequenceNorm q (fun k => ∑' n, w n * (shiftRight a n k + a (k + n))) ≤
      (∑' n, w n) * (2 * sequenceNorm q a) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  rw [← ENNReal.tsum_mul_right]
  apply sequenceNorm_sum_le hq
  intro n
  change eLpNorm (fun k => w n * (shiftRight a n k + a (k + n))) q Measure.count ≤ _
  rw [eLpNorm_const_mul_ennreal StronglyMeasurable.of_discrete.aestronglyMeasurable]
  apply mul_le_mul_right _ _
  refine (eLpNorm_add_le hq (f := shiftRight a n) (g := fun k => a (k + n))).trans ?_
  rw [two_mul]
  exact add_le_add (sequenceNorm_shift_right hq0 a n) (sequenceNorm_shift_left hq0 a n)

private theorem dyadicDifferenceNorm_eq (hq : 1 ≤ q) (s : ℝ) (f : EuclideanLp d p) :
    dyadicDifferenceNorm s q f = ‖f‖ₑ + sequenceNorm q (dyadicDifferenceSample s f) := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  rcases eq_or_ne q ∞ with rfl | ht
  · simp [dyadicDifferenceNorm, Specs.AN06.FunctionSpaces.dyadicDifferenceNorm, sequenceNorm_top]
  · simp [dyadicDifferenceNorm, Specs.AN06.FunctionSpaces.dyadicDifferenceNorm, ht,
      sequenceNorm_finite hq0 ht, one_div]

end Sequence

private theorem dyadicWeight_add_index (s : ℝ) (j n : ℕ) :
    dyadicWeight s (j + n) = dyadicWeight s j * dyadicWeight s n := by
  simp only [dyadicWeight_eq_pow, pow_add]

private theorem dyadicWeight_add_exponent (s t : ℝ) (n : ℕ) :
    dyadicWeight (s + t) n = dyadicWeight s n * dyadicWeight t n := by
  simp only [dyadicWeight, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

private theorem dyadicWeight_mono (n : ℕ) : Monotone (dyadicWeight · n) := by
  intro s t h
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

private def scaleOffset (j k : ℕ) : ℕ := if j ≤ k then k - j else j - k

private theorem weighted_scale_bound (s : ℝ) (j k : ℕ) :
    dyadicWeight s k * min 1 ((2 : ℝ) ^ j * dyadicRadius k) ≤
      dyadicWeight (max (s - 1) (-s)) (scaleOffset j k) * dyadicWeight s j := by
  by_cases h : j ≤ k
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have hrad : (2 : ℝ) ^ j * dyadicRadius (j + n) = dyadicWeight (-1) n := by
      change (2 : ℝ) ^ j * (2 : ℝ)⁻¹ ^ (j + n) = dyadicWeight (-1) n
      rw [pow_add, ← mul_assoc, inv_pow, mul_inv_cancel₀ (by positivity), one_mul,
        dyadicWeight_eq_pow, Real.rpow_neg_one]
    rw [hrad, scaleOffset, ite_eq_left h, Nat.add_sub_cancel_left, dyadicWeight_add_index]
    calc
      _ ≤ (dyadicWeight s j * dyadicWeight s n) * dyadicWeight (-1) n :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by
          exact mul_nonneg (dyadicWeight_pos _ _).le (dyadicWeight_pos _ _).le)
      _ = dyadicWeight (s - 1) n * dyadicWeight s j := by
        rw [mul_assoc, ← dyadicWeight_add_exponent, sub_eq_add_neg, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (dyadicWeight_mono n (le_max_left _ _)) (dyadicWeight_pos _ _).le
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [scaleOffset, ite_eq_right h, Nat.add_sub_cancel_left]
    calc
      _ ≤ dyadicWeight s k * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _)
        (dyadicWeight_pos _ _).le
      _ = dyadicWeight (-s) n * dyadicWeight s (k + n) := by
        rw [mul_one, dyadicWeight_add_index, mul_left_comm, ← dyadicWeight_add_exponent,
          neg_add_cancel, dyadicWeight_eq_pow 0 n, Real.rpow_zero, one_pow, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (dyadicWeight_mono n (le_max_right _ _)) (dyadicWeight_pos _ _).le

private theorem offset_sum_le (a w : ℕ → ℝ≥0∞) (k : ℕ) :
    (∑' j, w (scaleOffset j k) * a j) ≤
      ∑' n, w n * (shiftRight a n k + a (k + n)) := by
  let I (j : ℕ) : ℕ ⊕ ℕ := if j ≤ k then Sum.inl (k - j) else Sum.inr (j - k)
  let F : ℕ ⊕ ℕ → ℝ≥0∞ :=
    Sum.elim (fun n => w n * shiftRight a n k) (fun n => w n * a (k + n))
  have hI : Function.Injective I := by
    intro j l e
    by_cases hj : j ≤ k <;> by_cases hl : l ≤ k <;> simp [I, hj, hl] at e <;> omega
  have he (j : ℕ) : F (I j) = w (scaleOffset j k) * a j := by
    by_cases hj : j ≤ k
    · have h₁ : k - j ≤ k := Nat.sub_le _ _
      have h₂ : k - (k - j) = j := by omega
      simp [F, I, scaleOffset, shiftRight, hj, h₁, h₂]
    · have h₁ : k + (j - k) = j := by omega
      simp [F, I, scaleOffset, hj, h₁]
  calc
    _ = ∑' j, F (I j) := by simp_rw [he]
    _ ≤ ∑' i, F i := ENNReal.tsum_comp_le_tsum_of_injective hI F
    _ = _ := by
      rw [Summable.tsum_sum (f := F) ENNReal.summable ENNReal.summable]
      simp only [F, Sum.elim_inl, Sum.elim_inr, mul_add, ENNReal.tsum_add]

private theorem sample_bound_of_piece_bounds {s : ℝ} {C : ℝ≥0∞}
    (g : ℕ → EuclideanLp d p) (hgs : Summable g) (a : ℕ → ℝ≥0∞)
    (ha : ∀ j, a j = ENNReal.ofReal (dyadicWeight s j) * ‖g j‖ₑ)
    (hg : ∀ (j : ℕ) (h : Euclidean d), ‖translationDifference h (g j)‖ₑ ≤
      C * ENNReal.ofReal (min 1 ((2 : ℝ) ^ j * ‖h‖)) * ‖g j‖ₑ) (k : ℕ) :
    dyadicDifferenceSample s (∑' j, g j) k ≤
      C * ∑' n, ENNReal.ofReal (dyadicWeight (max (s - 1) (-s)) n) *
        (shiftRight a n k + a (k + n)) := by
  let w (n : ℕ) := ENNReal.ofReal (dyadicWeight (max (s - 1) (-s)) n)
  rw [dyadicDifferenceSample_eq]
  change ENNReal.ofReal (dyadicWeight s k) * (⨆ h : Euclidean d, ⨆ _ : ‖h‖ ≤ dyadicRadius k,
    ‖translateLp h (∑' j, g j) - ∑' j, g j‖ₑ) ≤ _
  simp only [ENNReal.mul_iSup]
  apply iSup_le
  intro h
  apply iSup_le
  intro hh
  rw [← translationDifference_apply, (translationDifference h).map_tsum hgs]
  have hsum := tsum_of_enorm_bounded (f := fun j => translationDifference h (g j))
    (g := fun j => ‖translationDifference h (g j)‖ₑ) ENNReal.summable.hasSum (fun _ => le_rfl)
  refine (mul_le_mul_right hsum _).trans ?_
  rw [← ENNReal.tsum_mul_left]
  calc
    _ ≤ ∑' j, C * (w (scaleOffset j k) * a j) := by
      apply ENNReal.tsum_le_tsum
      intro j
      apply (mul_le_mul_right (hg j h) _).trans
      rw [ha j]
      have hle := (mul_le_mul_of_nonneg_left
        (min_le_min le_rfl (mul_le_mul_of_nonneg_left hh (by positivity)))
        (dyadicWeight_pos s k).le).trans (weighted_scale_bound s j k)
      calc
        _ = C * (ENNReal.ofReal (dyadicWeight s k * min 1 ((2 : ℝ) ^ j * ‖h‖)) * ‖g j‖ₑ) := by
          rw [ENNReal.ofReal_mul (dyadicWeight_pos _ _).le]
          ac_rfl
        _ ≤ C * (ENNReal.ofReal
            (dyadicWeight (max (s - 1) (-s)) (scaleOffset j k) * dyadicWeight s j) * ‖g j‖ₑ) :=
          mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _) _
        _ = _ := by
          rw [ENNReal.ofReal_mul (dyadicWeight_pos _ _).le, mul_assoc]
    _ = C * ∑' j, w (scaleOffset j k) * a j := ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul_right (offset_sum_le a w k) _

/-- A tempered distribution of finite inhomogeneous Besov norm has a regular
representative with controlled first-difference norm. -/
theorem besov_to_difference : Specs.AN06.FunctionSpaces.besovToDifferenceType := by
  intro d hd χ s p q hp hq hs hs'
  obtain ⟨A, hA, hAfinite, htrans⟩ := dyadic_translation_bound (p := p) hd χ
  obtain ⟨D, hD, hDfinite, hcont⟩ := continuous_dyadic_differenceNorm s q hs hs' hq.out
  let L := ENNReal.ofReal (∑' j, dyadicWeight (-s) j)
  let w (n : ℕ) := ENNReal.ofReal (dyadicWeight (max (s - 1) (-s)) n)
  let W := ∑' n, w n
  have hW : W < ∞ :=
    (summable_dyadicWeight (max_lt (sub_neg.mpr hs') (neg_neg_of_pos hs))).tsum_ofReal_lt_top
  let C := D * (1 + (L + A * W * 2))
  have hC : 0 < C :=
    ENNReal.mul_pos (zero_lt_one.trans_le hD).ne'
      (by exact (zero_lt_one.trans_le (le_add_of_nonneg_right zero_le)).ne')
  have hCfinite : C < ∞ := ENNReal.mul_lt_top hDfinite
    (ENNReal.add_lt_top.mpr ⟨by simp, ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top (ENNReal.mul_lt_top hAfinite hW) (by simp)⟩⟩)
  refine ⟨C, hC, hCfinite, fun u hu => ?_⟩
  obtain ⟨g, hgs, hgreg, hseq, hfreg, hLp⟩ := regular_dyadic_reconstruction χ hs u hu
  let f := ∑' j, g j
  let a := besovSequence χ s p u
  let b (k : ℕ) := ∑' n, w n * (shiftRight a n k + a (k + n))
  have hsample (k : ℕ) : dyadicDifferenceSample s f k ≤ A * b k :=
    sample_bound_of_piece_bounds g hgs.of_norm a hseq
      (fun j h => htrans j u (g j) (hgreg j) h) k
  have hcount : sequenceNorm q (dyadicDifferenceSample s f) ≤
      (A * W * 2) * besovNorm χ s p q u := by
    calc
      _ ≤ sequenceNorm q (fun k => A * b k) :=
        eLpNorm_mono_enorm StronglyMeasurable.of_discrete.aestronglyMeasurable
          (fun k => by simpa only [enorm_eq_self] using hsample k)
      _ = A * sequenceNorm q b :=
        eLpNorm_const_mul_ennreal StronglyMeasurable.of_discrete.aestronglyMeasurable
      _ ≤ A * (W * (2 * besovNorm χ s p q u)) :=
        mul_le_mul_right (sequenceNorm_weighted_shifts_le hq.out a w) _
      _ = _ := by simp only [mul_assoc]
  refine ⟨f, hfreg, (hcont hp.out f).1.trans ?_⟩
  rw [dyadicDifferenceNorm_eq hq.out]
  calc
    _ ≤ D * (L * besovNorm χ s p q u + (A * W * 2) * besovNorm χ s p q u) :=
      mul_le_mul_right (add_le_add hLp hcount) _
    _ = D * ((L + A * W * 2) * besovNorm χ s p q u) := by rw [add_mul]
    _ ≤ C * besovNorm χ s p q u := by
      simp only [C, mul_assoc]
      exact mul_le_mul_right (mul_le_mul_left (le_add_of_nonneg_left zero_le) _) _

end

end AN06.FunctionSpaces

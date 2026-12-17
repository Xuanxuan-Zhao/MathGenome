import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RealFourier
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section

open MeasureTheory Complex FourierTransform
open scoped FourierTransform ContDiff

namespace ArithmeticShiftLaws.RealFourier


/-- The Fourier transform with phase `exp(i v x)`. -/
abbrev transform := Specs.ArithmeticShiftLaws.RealFourier.transform

/-- The Fourier transform with phase `exp(-i v x)`. -/
abbrev transformNeg := Specs.ArithmeticShiftLaws.RealFourier.transformNeg

private theorem two_pi_ne_zero : (2 * Real.pi : ℝ) ≠ 0 := by positivity

theorem transform_eq_fourier (f : ℝ → ℂ) (v : ℝ) :
    transform f v = 𝓕 f (v / (-(2 * Real.pi))) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold transform Specs.ArithmeticShiftLaws.RealFourier.transform
  congr 1
  funext x
  rw [smul_eq_mul, mul_comm (cexp _)]
  congr 2
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem transform_neg (f : ℝ → ℂ) (v : ℝ) : transformNeg f v = transform f (-v) := by
  unfold transform transformNeg Specs.ArithmeticShiftLaws.RealFourier.transform
    Specs.ArithmeticShiftLaws.RealFourier.transformNeg
  simp

private theorem fourier_eq_transform (f : ℝ → ℂ) (u : ℝ) :
    𝓕 f u = transform f (-(2 * Real.pi) * u) := by
  rw [transform_eq_fourier, mul_div_cancel_left₀ _ (neg_ne_zero.mpr two_pi_ne_zero)]

private theorem compactSupport_iteratedDeriv {f : ℝ → ℂ} (hs : HasCompactSupport f) (k : ℕ) :
    HasCompactSupport (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hs
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem decay (f : ℝ → ℂ) (hs : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, ‖transform f v‖ ≤ C / (1 + v ^ 2) := by
  have hi (k : ℕ) (hk : k ≤ 2) : Integrable (iteratedDeriv k f) :=
    (hf.continuous_iteratedDeriv k (by exact_mod_cast hk)).integrable_of_hasCompactSupport
      (compactSupport_iteratedDeriv hs k)
  let M := (∫ x : ℝ, ‖f x‖) + (4 * Real.pi ^ 2)⁻¹ * ∫ x : ℝ, ‖iteratedDeriv 2 f x‖
  let A : ℝ := 2 * Real.pi
  refine ⟨(1 + A ^ 2) * (|M| + 1), by positivity, fun v ↦ ?_⟩
  rw [le_div_iff₀ (by positivity), mul_comm ‖transform f v‖]
  let u := v / (-A)
  have hv : -A * u = v := mul_div_cancel₀ v (neg_ne_zero.mpr two_pi_ne_zero)
  have hscale : 1 + v ^ 2 ≤ (1 + A ^ 2) * (1 + u ^ 2) := by
    rw [← hv, mul_pow, neg_sq]
    nlinarith only [sq_nonneg A, sq_nonneg u]
  rw [transform_eq_fourier]
  change (1 + v ^ 2) * ‖𝓕 f u‖ ≤ _
  calc
    _ ≤ ((1 + A ^ 2) * (1 + u ^ 2)) * ‖𝓕 f u‖ :=
      mul_le_mul_of_nonneg_right hscale (norm_nonneg _)
    _ = (1 + A ^ 2) * ((1 + u ^ 2) * ‖𝓕 f u‖) := by ring
    _ ≤ (1 + A ^ 2) * (|M| + 1) :=
      mul_le_mul_of_nonneg_left
        ((Real.one_add_sq_mul_norm_fourier_le hf hi u).trans
          ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (by positivity)

theorem decayNeg (f : ℝ → ℂ) (hs : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, ‖transformNeg f v‖ ≤ C / (1 + v ^ 2) := by
  obtain ⟨C, hC, h⟩ := decay f hs hf
  exact ⟨C, hC, fun v ↦ by simpa [transform_neg] using h (-v)⟩

theorem integrable_transform (f : ℝ → ℂ) (hs : HasCompactSupport f) (hf : ContDiff ℝ 2 f) :
    Integrable (transform f) := by
  obtain ⟨C, -, hC⟩ := decay f hs hf
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hs
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hi
  have ht : Continuous (transform f) := by
    rw [show transform f = fun v ↦ 𝓕 f (v / (-(2 * Real.pi))) from
      funext (transform_eq_fourier f)]
    exact hc.comp
      (continuous_id.div_const (-(2 * Real.pi)))
  apply (integrable_inv_one_add_sq.const_mul C).mono' ht.aestronglyMeasurable
  exact ae_of_all _ fun v ↦ by simpa only [div_eq_mul_inv] using hC v

theorem inversion (f : ℝ → ℂ) (hs : HasCompactSupport f) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    f x = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ v : ℝ, transform f v * cexp (-(I * v * x)) := by
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hs
  have hit : Integrable (𝓕 f) := by
    rw [show 𝓕 f = fun u ↦ transform f (-(2 * Real.pi) * u) from
      funext (fourier_eq_transform f)]
    exact
      (integrable_transform f hs hf).comp_mul_left' (neg_ne_zero.mpr two_pi_ne_zero)
  calc
    f x = 𝓕⁻ (𝓕 f) x := (congrFun (hf.continuous.fourierInv_fourier_eq hi hit) x).symm
    _ = ∫ u : ℝ, transform f (-(2 * Real.pi) * u) *
          cexp (-(I * (↑(-(2 * Real.pi) * u) : ℂ) * x)) := by
      rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
      apply integral_congr_ae
      exact ae_of_all _ fun u ↦ by
        dsimp only
        rw [smul_eq_mul, mul_comm (cexp _), fourier_eq_transform]
        congr 2
        push_cast
        ring
    _ = _ := by
      rw [Measure.integral_comp_mul_left
        (fun v : ℝ ↦ transform f v * cexp (-(I * v * x))) (-(2 * Real.pi))]
      simp only [inv_neg, abs_neg, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)),
        Complex.real_smul]
      push_cast
      norm_num

theorem inversionNeg (f : ℝ → ℂ) (hs : HasCompactSupport f) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    f x = (2 * (Real.pi : ℂ))⁻¹ *
      ∫ v : ℝ, transformNeg f v * cexp (I * v * x) := by
  rw [inversion f hs hf x]
  congr 1
  have h (v : ℝ) :
      transformNeg f v * cexp (I * v * x) =
        (fun u : ℝ ↦ transform f u * cexp (-(I * u * x))) ((-1) * v) := by
    simp [transform_neg]
  simp_rw [h]
  rw [Measure.integral_comp_mul_left
    (fun v : ℝ ↦ transform f v * cexp (-(I * v * x))) (-1)]
  norm_num

theorem gaussian (t : ℝ) :
    (∫ x : ℝ, (Real.exp (-x ^ 2) : ℂ) * cexp (I * t * x)) =
      (Real.sqrt Real.pi * Real.exp (-(t ^ 2) / 4) : ℝ) := by
  have hπ : ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) = (Real.sqrt Real.pi : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow Real.pi_pos.le]
    norm_num
  calc
    _ = ∫ x : ℝ, cexp ((-1 : ℂ) * x ^ 2 + (I * t) * x + 0) := by
      apply integral_congr_ae
      exact ae_of_all _ fun x ↦ by
        dsimp only
        rw [ofReal_exp, ← exp_add]
        push_cast
        ring_nf
    _ = _ := by
      rw [integral_cexp_quadratic (by norm_num : ((-1 : ℂ).re) < 0)]
      simp only [neg_neg, div_one, hπ, zero_sub, ofReal_mul, ofReal_exp]
      congr 2
      push_cast
      rw [mul_pow, I_sq]
      ring

/-- Plancherel in angular frequency, with the Jacobian `2π`. -/
private theorem transform_norm_sq (f : ℝ → ℂ) (hs : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) :
    Integrable (fun v : ℝ ↦ ‖transform f v‖ ^ 2) ∧
      (∫ v : ℝ, ‖transform f v‖ ^ 2) = 2 * Real.pi * ∫ x : ℝ, ‖f x‖ ^ 2 := by
  let g := hs.toSchwartzMap hf
  have hg (v : ℝ) : transform f v = 𝓕 g ((-(2 * Real.pi))⁻¹ * v) := by
    rw [transform_eq_fourier, SchwartzMap.fourier_coe, div_eq_inv_mul]
    rfl
  simp only [hg]
  constructor
  · exact (((𝓕 g).memLp 2).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).comp_mul_left'
      (inv_ne_zero (neg_ne_zero.mpr two_pi_ne_zero))
  · rw [Measure.integral_comp_inv_mul_left (fun v : ℝ ↦ ‖𝓕 g v‖ ^ 2),
      SchwartzMap.integral_norm_sq_fourier, abs_neg, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    rfl

private theorem transform_deriv (f : ℝ → ℂ) (hs : HasCompactSupport f)
    (hf : ContDiff ℝ ∞ f) (v : ℝ) :
    transform (deriv f) v = -(I * v) * transform f v := by
  obtain ⟨hd, hf'⟩ := contDiff_infty_iff_deriv.mp hf
  have hi := hf.continuous.integrable_of_hasCompactSupport (μ := volume) hs
  have hi' := hf'.continuous.integrable_of_hasCompactSupport (μ := volume) hs.deriv
  simp only [transform_eq_fourier]
  rw [Real.fourier_deriv hi hd hi']
  dsimp only
  rw [smul_eq_mul]
  congr 1
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

theorem weightedPlancherel (f : ℝ → ℂ) (hs : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) :
    Integrable (fun v : ℝ ↦ (1 + v ^ 2) * ‖transform f v‖ ^ 2) ∧
    (∫ v : ℝ, (1 + v ^ 2) * ‖transform f v‖ ^ 2) =
      2 * Real.pi * ((∫ x : ℝ, ‖f x‖ ^ 2) + (∫ x : ℝ, ‖deriv f x‖ ^ 2)) := by
  have hf' := (contDiff_infty_iff_deriv.mp hf).2
  obtain ⟨hi, h⟩ := transform_norm_sq f hs hf
  obtain ⟨hi', h'⟩ := transform_norm_sq (deriv f) hs.deriv hf'
  have hweight (v : ℝ) :
      (1 + v ^ 2) * ‖transform f v‖ ^ 2 =
        ‖transform f v‖ ^ 2 + ‖transform (deriv f) v‖ ^ 2 := by
    rw [transform_deriv f hs hf]
    simp only [norm_mul, norm_neg, norm_I, norm_real, Real.norm_eq_abs, one_mul,
      mul_pow, sq_abs]
    ring
  simp_rw [hweight]
  refine ⟨hi.add hi', ?_⟩
  rw [integral_add hi hi', h, h', mul_add]

end ArithmeticShiftLaws.RealFourier

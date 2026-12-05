import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.DaubechiesScaling
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Construction of the real four-coefficient Daubechies scaling function. -/

open MeasureTheory Filter Set
open scoped FourierTransform Convolution Topology

namespace AN06.Wavelets.Daubechies

noncomputable section

abbrev m₀ := Specs.AN06.Wavelets.Daubechies.m₀
abbrev m₁ := Specs.AN06.Wavelets.Daubechies.m₁
abbrev decayExponent := Specs.AN06.Wavelets.Daubechies.decayExponent
abbrev cascade := Specs.AN06.Wavelets.Daubechies.cascade
abbrev transform := Specs.AN06.Wavelets.Daubechies.transform
abbrev IsScalingFunction := Specs.AN06.Wavelets.Daubechies.IsScalingFunction

open Specs.AN06.Wavelets.Daubechies
  (phase a b lowPassFactor averagingFactor mesh box triangle partialProduct)

private theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  unfold phase
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

@[simp] private theorem phase_zero : phase 0 = 1 := by simp [phase]

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := by
  have h : -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) =
      ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [phase, h, Complex.norm_exp_ofReal_mul_I]

private theorem phase_int (k : ℤ) : phase k = 1 := by
  unfold phase
  push_cast
  rw [show -(2 : ℂ) * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
    (-(k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
  simpa only [Int.cast_neg] using Complex.exp_int_mul_two_pi_mul_I (-k)

theorem filter_factorization (t : ℝ) : m₀ t = averagingFactor t ^ 2 * lowPassFactor t := by
  have h₂ : phase (2 * t) = phase t ^ 2 := by
    rw [two_mul, phase_add, pow_two]
  have h₃ : phase (3 * t) = phase t ^ 3 := by
    rw [show 3 * t = 2 * t + t by ring, phase_add, h₂]
    ring
  change Specs.AN06.Wavelets.Daubechies.m₀ t = _
  unfold Specs.AN06.Wavelets.Daubechies.m₀ averagingFactor lowPassFactor a b
  rw [h₂, h₃]
  push_cast
  ring

private theorem mesh_succ (n : ℕ) : mesh (n + 1) = mesh n / 2 := by
  simp [mesh, pow_succ, div_eq_mul_inv]

private theorem mesh_nonneg (n : ℕ) : 0 ≤ mesh n := by
  unfold mesh
  positivity

private theorem triangle_apply (x : ℝ) :
    triangle x = max 0 (min 1 x - max 0 (x - 1)) := by
  unfold triangle
  change (∫ y : ℝ, box y * box (x - y)) = _
  have h : (fun y : ℝ => box y * box (x - y)) =
      (Icc (max 0 (x - 1)) (min 1 x)).indicator (fun _ => (1 : ℝ)) := by
    funext y
    have hy : y ∈ Icc (max 0 (x - 1)) (min 1 x) ↔
        y ∈ Icc (0 : ℝ) 1 ∧ x - y ∈ Icc (0 : ℝ) 1 := by
      simp only [mem_Icc, max_le_iff, le_min_iff]
      constructor
      · intro h
        exact ⟨⟨h.1.1, h.2.1⟩, by constructor <;> linarith [h.1.2, h.2.2]⟩
      · rintro ⟨⟨hy0, hy1⟩, hx0, hx1⟩
        exact ⟨⟨hy0, by linarith⟩, hy1, by linarith⟩
    by_cases h1 : y ∈ Icc (0 : ℝ) 1 <;> by_cases h2 : x - y ∈ Icc (0 : ℝ) 1 <;>
      simp [box, Set.indicator, hy, h1, h2]
  rw [h, integral_indicator_const 1 measurableSet_Icc]
  simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal', max_comm]

private theorem triangle_continuous : Continuous triangle := by
  simp_rw [show triangle = _ from funext triangle_apply]
  fun_prop

private theorem triangle_support : Function.support triangle ⊆ Icc 0 2 := by
  intro x hx
  by_contra h
  apply hx
  rw [triangle_apply, max_eq_left]
  simp only [mem_Icc, not_and_or, not_le] at h
  rcases h with h | h
  · have h1 := min_le_right (1 : ℝ) x
    have h2 := le_max_left 0 (x - 1)
    linarith
  · have h1 := min_le_left (1 : ℝ) x
    have h2 := le_max_right 0 (x - 1)
    linarith

private theorem cascade_continuous (n : ℕ) : Continuous (cascade n) := by
  induction n with
  | zero => exact triangle_continuous
  | succ n ih =>
    change Continuous (fun x => a * cascade n x + b * cascade n (x - mesh (n + 1)))
    fun_prop

private theorem cascade_support_aux (n : ℕ) :
    Function.support (cascade n) ⊆ Icc 0 (3 - mesh n) := by
  induction n with
  | zero =>
    have h : (3 : ℝ) - mesh 0 = 2 := by norm_num [mesh]
    rw [h]
    exact triangle_support
  | succ n ih =>
    intro x hx
    by_contra hn
    have hm := mesh_nonneg (n + 1)
    have he := mesh_succ n
    have hleft : x ∉ Icc 0 (3 - mesh n) := by
      intro h
      exact hn ⟨h.1, by linarith [h.2]⟩
    have hright : x - mesh (n + 1) ∉ Icc 0 (3 - mesh n) := by
      intro h
      exact hn ⟨by linarith [h.1], by linarith [h.2]⟩
    have h₁ : cascade n x = 0 := by
      by_contra hh
      exact hleft (ih hh)
    have h₂ : cascade n (x - mesh (n + 1)) = 0 := by
      by_contra hh
      exact hright (ih hh)
    apply hx
    change a * cascade n x + b * cascade n (x - mesh (n + 1)) = 0
    rw [h₁, h₂, mul_zero, mul_zero, add_zero]

private theorem cascade_support (n : ℕ) : Function.support (cascade n) ⊆ Icc 0 3 :=
  (cascade_support_aux n).trans (Icc_subset_Icc_right (by linarith [mesh_nonneg n]))

private theorem compactSupport_of_support {E : Type*} [Zero E] {f : ℝ → E}
    (hf : Function.support f ⊆ Icc 0 3) : HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hf isClosed_Icc)

private theorem continuous_ofReal {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun x => (f x : ℂ)) := Complex.continuous_ofReal.comp hf

private theorem integrable_of_support {f : ℝ → ℝ} (hc : Continuous f)
    (hf : Function.support f ⊆ Icc 0 3) : Integrable (fun x => (f x : ℂ)) := by
  apply (continuous_ofReal hc).integrable_of_hasCompactSupport
  apply compactSupport_of_support
  intro x hx
  apply hf
  exact fun hn => hx (by simp [hn])

private theorem box_complex :
    (fun x => (box x : ℂ)) = (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) := by
  funext x
  by_cases h : x ∈ Icc (0 : ℝ) 1 <;> simp [box, Set.indicator, h]

private theorem box_integrable : Integrable (fun x => (box x : ℂ)) := by
  rw [box_complex]
  rw [integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const measure_Icc_lt_top.ne

private theorem transform_eq_integral (f : ℝ → ℝ) (t : ℝ) :
    transform f t = ∫ x, phase (x * t) * (f x : ℂ) := by
  change 𝓕 (fun x => (f x : ℂ)) t = _
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1 with x
  rw [smul_eq_mul, phase]
  push_cast
  congr 2
  ring

private theorem integrable_integrand {f : ℝ → ℝ} (hf : Integrable (fun x => (f x : ℂ)))
    (t : ℝ) : Integrable (fun x => phase (x * t) * (f x : ℂ)) := by
  have h := (Real.fourierIntegral_convergent_iff t).2 hf
  simp only [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Real.inner_apply] at h
  convert h using 2 with x
  unfold phase
  push_cast
  congr 2
  ring

private theorem triangle_transform (t : ℝ) : transform triangle t = transform box t ^ 2 := by
  have h : (fun x => (triangle x : ℂ)) =
      (fun x => (box x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => (box x : ℂ)) := by
    funext x
    change ((∫ y : ℝ, box y * box (x - y) : ℝ) : ℂ) =
      ∫ y : ℝ, (box y : ℂ) * (box (x - y) : ℂ)
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul]
  change 𝓕 (fun x => (triangle x : ℂ)) t = _
  rw [h, Real.fourier_mul_convolution_eq box_integrable box_integrable, pow_two]
  rfl

private theorem transform_shift (f : ℝ → ℝ) (u t : ℝ) :
    transform (fun x => f (x - u)) t = phase (u * t) * transform f t := by
  rw [transform_eq_integral, transform_eq_integral, ← integral_const_mul]
  rw [← integral_add_right_eq_self
    (fun x : ℝ => phase (x * t) * (f (x - u) : ℂ)) u]
  congr 1 with x
  rw [add_sub_cancel_right, add_mul, phase_add]
  ring

private theorem transform_combination {f g : ℝ → ℝ}
    (hf : Integrable (fun x => (f x : ℂ))) (hg : Integrable (fun x => (g x : ℂ)))
    (c d t : ℝ) :
    transform (fun x => c * f x + d * g x) t =
      (c : ℂ) * transform f t + (d : ℂ) * transform g t := by
  simp only [transform_eq_integral, ← integral_const_mul (r := (c : ℂ)),
    ← integral_const_mul (r := (d : ℂ))]
  rw [← integral_add ((integrable_integrand hf t).const_mul _) ((integrable_integrand hg t).const_mul _)]
  congr 1 with x
  push_cast
  ring

theorem cascade_transform (n : ℕ) (t : ℝ) :
    transform (cascade n) t = transform box t ^ 2 * partialProduct lowPassFactor n t := by
  induction n with
  | zero =>
    rw [show cascade 0 = triangle from rfl]
    simpa [partialProduct] using triangle_transform t
  | succ n ih =>
    have hi := integrable_of_support (cascade_continuous n) (cascade_support n)
    have hj : Integrable (fun x => (cascade n (x - mesh (n + 1)) : ℂ)) :=
      hi.comp_sub_right _
    change transform (fun x => a * cascade n x + b * cascade n (x - mesh (n + 1))) t = _
    rw [transform_combination hi hj, transform_shift, ih]
    unfold partialProduct lowPassFactor
    rw [Finset.prod_range_succ]
    ring

private theorem box_transform_interval (t : ℝ) :
    transform box t = ∫ x in (0 : ℝ)..1, phase (x * t) := by
  rw [transform_eq_integral]
  have hp : (fun x : ℝ => phase (x * t) * (box x : ℂ)) =
      (Icc (0 : ℝ) 1).indicator (fun x => phase (x * t)) := by
    funext x
    have hc := congrFun box_complex x
    rw [hc]
    by_cases h : x ∈ Icc (0 : ℝ) 1 <;> simp [Set.indicator, h]
  rw [hp, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

private def phaseCoefficient (t : ℝ) : ℂ := -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)

private theorem phaseCoefficient_ne_zero {t : ℝ} (ht : t ≠ 0) :
    phaseCoefficient t ≠ 0 := by
  unfold phaseCoefficient
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr ht)

private theorem box_transform_formula {t : ℝ} (ht : t ≠ 0) :
    transform box t = (phase t - 1) / phaseCoefficient t := by
  rw [box_transform_interval]
  have h (x : ℝ) : phase (x * t) = Complex.exp (phaseCoefficient t * (x : ℂ)) := by
    unfold phase phaseCoefficient
    push_cast
    congr 1
    ring
  simp_rw [h, integral_exp_mul_complex (phaseCoefficient_ne_zero ht)]
  have h1 := h 1
  simp only [one_mul, Complex.ofReal_one, mul_one] at h1
  simp [h1]

@[simp] private theorem box_transform_zero : transform box 0 = 1 := by
  simp [box_transform_interval]

private theorem box_transform_int {k : ℤ} (hk : k ≠ 0) : transform box k = 0 := by
  rw [box_transform_formula (Int.cast_ne_zero.mpr hk), phase_int, sub_self, zero_div]

private theorem box_transform_norm_le_one (t : ℝ) : ‖transform box t‖ ≤ 1 := by
  rw [box_transform_interval]
  have h := intervalIntegral.norm_integral_le_integral_norm
    (f := fun x : ℝ => phase (x * t)) (μ := volume) (a := 0) (b := 1)
    (by norm_num : (0 : ℝ) ≤ 1)
  simpa [phase_norm] using h

private theorem box_transform_decay (t : ℝ) : ‖transform box t‖ ≤ 2 / (1 + |t|) := by
  have hbase : 0 < 1 + |t| := by positivity
  by_cases ht : |t| ≤ 1
  · exact (box_transform_norm_le_one t).trans ((le_div_iff₀ hbase).2 (by linarith))
  · have ht' : 0 < |t| := lt_trans zero_lt_one (lt_of_not_ge ht)
    rw [box_transform_formula (abs_pos.mp ht'), norm_div]
    have hden : ‖phaseCoefficient t‖ = 2 * Real.pi * |t| := by
      simp [phaseCoefficient, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
    rw [hden]
    have hnum : ‖phase t - 1‖ ≤ 2 := by
      have h := norm_sub_le (phase t) 1
      rw [phase_norm, norm_one] at h
      norm_num at h ⊢
      exact h
    calc
      ‖phase t - 1‖ / (2 * Real.pi * |t|) ≤ 2 / (2 * Real.pi * |t|) :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 2 / (1 + |t|) := by
        apply div_le_div_of_nonneg_left (by norm_num) hbase
        have hpi : 1 ≤ Real.pi := one_le_two.trans Real.two_le_pi
        nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (abs_nonneg t)]

private theorem phase_close (t : ℝ) : ‖phase t - 1‖ ≤ (2 * Real.pi) * |t| := by
  have hp : phase t = Complex.exp (Complex.I * ((-2 * Real.pi * t : ℝ) : ℂ)) := by
    unfold phase
    push_cast
    congr 1
    ring
  rw [hp]
  convert (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -2 * Real.pi * t)) using 1
  simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]

private theorem sqrt_bounds : 1 < Real.sqrt 3 ∧ Real.sqrt 3 < 2 := by
  constructor
  · exact (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

private theorem a_add_b : a + b = 1 := by unfold a b; ring

private theorem factor_norm_large (t : ℝ) : ‖lowPassFactor t‖ ≤ Real.sqrt 3 := by
  unfold lowPassFactor
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by unfold a; positivity),
    abs_of_nonpos (by unfold b; linarith [sqrt_bounds.1])]
  unfold a b
  ring_nf
  exact le_rfl

private def factorSlope : ℝ := |b| * (2 * Real.pi)

private theorem factorSlope_nonneg : 0 ≤ factorSlope := by
  unfold factorSlope
  positivity

private theorem factor_close (t : ℝ) :
    ‖lowPassFactor t - 1‖ ≤ factorSlope * |t| := by
  have ha : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast a_add_b
  rw [show lowPassFactor t - 1 = (b : ℂ) * (phase t - 1) by unfold lowPassFactor; linear_combination ha,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  simpa [factorSlope, mul_assoc] using
    mul_le_mul_of_nonneg_left (phase_close t) (abs_nonneg b)

private theorem factor_norm_small (t : ℝ) : ‖lowPassFactor t‖ ≤ Real.exp (factorSlope * |t|) := by
  calc
    ‖lowPassFactor t‖ ≤ ‖lowPassFactor t - 1‖ + 1 := by
      simpa using norm_add_le (lowPassFactor t - 1) 1
    _ ≤ factorSlope * |t| + 1 := add_le_add_left (factor_close t) 1
    _ ≤ Real.exp (factorSlope * |t|) := Real.add_one_le_exp _

private theorem partialProduct_zero (f : ℝ → ℂ) (t : ℝ) : partialProduct f 0 t = 1 := by
  simp [partialProduct]

private theorem partialProduct_head (f : ℝ → ℂ) (n : ℕ) (t : ℝ) :
    partialProduct f (n + 1) t = f (t / 2) * partialProduct f n (t / 2) := by
  unfold partialProduct
  rw [Finset.prod_range_succ', mul_comm]
  have h : mesh (0 + 1) * t = t / 2 := by norm_num [mesh]; ring
  rw [h]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  rw [mesh_succ (j + 1)]
  ring

private theorem product_norm_exp (n : ℕ) (t : ℝ) :
    ‖partialProduct lowPassFactor n t‖ ≤ Real.exp (factorSlope * |t|) := by
  induction n generalizing t with
  | zero =>
    rw [partialProduct_zero, norm_one, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg factorSlope_nonneg (abs_nonneg t))
  | succ n ih =>
    rw [partialProduct_head, norm_mul]
    calc
      _ ≤ Real.exp (factorSlope * |t / 2|) * Real.exp (factorSlope * |t / 2|) :=
        mul_le_mul (factor_norm_small _) (ih _) (norm_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring

private def growthExponent : ℝ := Real.log (Real.sqrt 3) / Real.log 2

private theorem growthExponent_pos : 0 < growthExponent :=
  div_pos (Real.log_pos sqrt_bounds.1) (Real.log_pos one_lt_two)

private theorem decayExponent_gt_one : 1 < decayExponent := by
  change 1 < 2 - growthExponent
  have hlog := Real.log_lt_log (lt_trans zero_lt_one sqrt_bounds.1) sqrt_bounds.2
  have hg : growthExponent < 1 := by
    unfold growthExponent
    exact (div_lt_one (Real.log_pos one_lt_two)).2 hlog
  linarith

private theorem two_rpow_growth : (2 : ℝ) ^ growthExponent = Real.sqrt 3 := by
  rw [Real.rpow_def_of_pos (by norm_num), growthExponent,
    mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (lt_trans zero_lt_one sqrt_bounds.1)]

-- Above the threshold, the factor √3 is canceled by halving the frequency.
private theorem product_norm_growth (n : ℕ) (t : ℝ) :
    ‖partialProduct lowPassFactor n t‖ ≤
      Real.exp (2 * factorSlope) * (max 1 |t|) ^ growthExponent := by
  induction n generalizing t with
  | zero =>
    rw [partialProduct_zero, norm_one]
    have h1 : 1 ≤ Real.exp (2 * factorSlope) := Real.one_le_exp (mul_nonneg (by norm_num) factorSlope_nonneg)
    have h2 : 1 ≤ (max 1 |t|) ^ growthExponent :=
      Real.one_le_rpow (le_max_left _ _) growthExponent_pos.le
    nlinarith
  | succ n ih =>
    by_cases h : |t| ≤ 2
    · have h1 : Real.exp (factorSlope * |t|) ≤ Real.exp (2 * factorSlope) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg factorSlope_nonneg (sub_nonneg.mpr h)]
      have h2 : 1 ≤ (max 1 |t|) ^ growthExponent :=
        Real.one_le_rpow (le_max_left _ _) growthExponent_pos.le
      exact (product_norm_exp _ _).trans (h1.trans (le_mul_of_one_le_right (by positivity) h2))
    · have ht : 2 < |t| := lt_of_not_ge h
      have ha : |t / 2| = |t| / 2 := by rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      rw [partialProduct_head, norm_mul]
      calc
        _ ≤ Real.sqrt 3 * (Real.exp (2 * factorSlope) * max 1 |t / 2| ^ growthExponent) :=
          mul_le_mul (factor_norm_large _) (ih _) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = _ := by
          rw [ha, max_eq_right (by linarith : 1 ≤ |t| / 2),
            max_eq_right (by linarith : 1 ≤ |t|), ← two_rpow_growth]
          rw [mul_left_comm, ← Real.mul_rpow (by norm_num) (by positivity),
            show 2 * (|t| / 2) = |t| by ring]

theorem cascade_decay :
    1 < decayExponent ∧ ∃ C : ℝ, 0 < C ∧ ∀ n t,
      ‖transform (cascade n) t‖ ≤ C * (1 + |t|) ^ (-decayExponent) := by
  refine ⟨decayExponent_gt_one, 4 * Real.exp (2 * factorSlope), by positivity, ?_⟩
  intro n t
  rw [cascade_transform, norm_mul, norm_pow]
  have ht : 0 < 1 + |t| := by positivity
  have hp := product_norm_growth n t
  have hg : max 1 |t| ^ growthExponent ≤ (1 + |t|) ^ growthExponent :=
    Real.rpow_le_rpow (by positivity) (max_le (by linarith [abs_nonneg t]) (by linarith))
      growthExponent_pos.le
  calc
    _ ≤ (2 / (1 + |t|)) ^ 2 * (Real.exp (2 * factorSlope) * (1 + |t|) ^ growthExponent) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (box_transform_decay t) 2)
        (hp.trans (mul_le_mul_of_nonneg_left hg (Real.exp_nonneg _))) (norm_nonneg _) (by positivity)
    _ = _ := by
      change _ = 4 * Real.exp (2 * factorSlope) * (1 + |t|) ^ (-(2 - growthExponent))
      rw [div_pow, show -(2 - growthExponent) = growthExponent - (↑(2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_sub_natCast ht.ne']
      norm_num only [Nat.cast_ofNat, OfNat.ofNat]
      ring

private theorem phase_continuous : Continuous phase := by
  unfold phase
  fun_prop

private theorem transform_continuous {f : ℝ → ℝ} (hf : Integrable (fun x => (f x : ℂ))) :
    Continuous (transform f) := by
  change Continuous (𝓕 (fun x => (f x : ℂ)))
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hf

private theorem averaging_close (t : ℝ) : ‖averagingFactor t - 1‖ ≤ Real.pi * |t| := by
  rw [show averagingFactor t - 1 = (phase t - 1) / 2 by unfold averagingFactor; ring,
    norm_div]
  have h := phase_close t
  norm_num at *
  linarith

private theorem partialProduct_locallyUniform {f : ℝ → ℂ} {C : ℝ}
    (hf : Continuous f) (hC : 0 ≤ C) (h : ∀ t, ‖f t - 1‖ ≤ C * |t|) :
    TendstoLocallyUniformly (partialProduct f) (fun t => ∏' j, f (mesh (j + 1) * t)) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.bddAbove_image (continuous_abs.continuousOn)
  have hs : Summable (fun n : ℕ => C * R * mesh (n + 1)) :=
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp_injective
      (Nat.succ_injective)).mul_left _
  have hh := hs.hasProdUniformlyOn_nat_one_add
    (f := fun n t => f (mesh (n + 1) * t) - 1) hK
    (Eventually.of_forall fun n t ht => by
      refine (h _).trans ?_
      rw [abs_mul, abs_of_nonneg (mesh_nonneg _)]
      calc
        _ ≤ C * (mesh (n + 1) * R) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hR (mem_image_of_mem _ ht)) (mesh_nonneg _)) hC
        _ = _ := by ring)
    (fun n => (hf.comp (continuous_const.mul continuous_id)).continuousOn.sub continuousOn_const)
  change TendstoUniformlyOn (fun n t => ∏ j ∈ Finset.range n, f (mesh (j + 1) * t)) _ _ _
  simpa only [add_sub_cancel] using hh.tendstoUniformlyOn_finsetRange

private def factorLimit (t : ℝ) : ℂ := ∏' j, lowPassFactor (mesh (j + 1) * t)

private theorem factor_product :
    TendstoLocallyUniformly (partialProduct lowPassFactor) factorLimit atTop := by
  apply partialProduct_locallyUniform _ factorSlope_nonneg factor_close
  exact continuous_const.add (continuous_const.mul phase_continuous)

private theorem factorLimit_continuous : Continuous factorLimit :=
  factor_product.continuous (Frequently.of_forall fun n => by
    unfold partialProduct lowPassFactor
    exact continuous_finsetProd _ fun _ _ =>
      continuous_const.add (continuous_const.mul (phase_continuous.comp
        (continuous_const.mul continuous_id))))

private theorem box_refinement (t : ℝ) :
    transform box t = averagingFactor (t / 2) * transform box (t / 2) := by
  by_cases ht : t = 0
  · subst t
    norm_num [averagingFactor]
  · have hh : t / 2 ≠ 0 := div_ne_zero ht (by norm_num)
    rw [box_transform_formula ht, box_transform_formula hh]
    have hphase : phase t = phase (t / 2) * phase (t / 2) := by
      conv_lhs => rw [show t = t / 2 + t / 2 by ring, phase_add]
    have hcoef : phaseCoefficient (t / 2) = phaseCoefficient t / 2 := by
      unfold phaseCoefficient
      push_cast
      ring
    rw [hphase, hcoef]
    unfold averagingFactor
    field_simp [phaseCoefficient_ne_zero ht]
    ring

-- Iterating box refinement gives the same limit as the binary Riemann sums.
private theorem box_partialProduct (n : ℕ) (t : ℝ) :
    transform box t = partialProduct averagingFactor n t * transform box (mesh n * t) := by
  induction n generalizing t with
  | zero => simp [partialProduct, mesh]
  | succ n ih =>
    rw [box_refinement t, ih (t / 2), partialProduct_head, mesh_succ]
    rw [show mesh n / 2 * t = mesh n * (t / 2) by ring]
    ring

private theorem averaging_product :
    TendstoLocallyUniformly (partialProduct averagingFactor) (transform box) atTop := by
  have h := partialProduct_locallyUniform
    (f := averagingFactor)
    (by unfold averagingFactor; exact (continuous_const.add phase_continuous).div_const 2)
    Real.pi_pos.le averaging_close
  have heq : (fun t => ∏' j, averagingFactor (mesh (j + 1) * t)) = transform box := by
    funext t
    have hm : Tendsto mesh atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hb : Tendsto (fun n => transform box (mesh n * t)) atTop (𝓝 1) := by
      have ht : Tendsto (fun n => mesh n * t) atTop (𝓝 0) := by
        simpa using hm.mul_const t
      have hFt := (transform_continuous box_integrable).continuousAt (x := 0)
      have hF : Tendsto (transform box) (𝓝 0) (𝓝 1) := by
        simpa only [box_transform_zero] using hFt.tendsto
      exact hF.comp ht
    have hp := (h.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)).mul hb
    simp only [mul_one] at hp
    apply tendsto_nhds_unique hp
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => transform box t) atTop
      (𝓝 (transform box t))) using 1
    exact funext fun n => (box_partialProduct n t).symm
  rwa [heq] at h

private def frequencyLimit (t : ℝ) : ℂ := transform box t ^ 2 * factorLimit t

private theorem frequencyLimit_continuous : Continuous frequencyLimit :=
  ((transform_continuous box_integrable).pow 2).mul factorLimit_continuous

private theorem filter_product :
    TendstoLocallyUniformly (partialProduct m₀) frequencyLimit atTop := by
  have hc := transform_continuous box_integrable
  have h := (averaging_product.mul₀ averaging_product hc hc).mul₀ factor_product
    (hc.mul hc) factorLimit_continuous
  have hp (n : ℕ) (t : ℝ) :
      partialProduct m₀ n t =
        (partialProduct averagingFactor n t * partialProduct averagingFactor n t) *
          partialProduct lowPassFactor n t := by
    unfold partialProduct
    simp only [filter_factorization, pow_two, Finset.prod_mul_distrib]
  rw [show partialProduct m₀ = _ from funext fun n => funext (hp n)]
  change TendstoLocallyUniformly _ (fun t => transform box t ^ 2 * factorLimit t) _
  simp_rw [pow_two]
  exact h

private theorem cascade_limit (t : ℝ) :
    Tendsto (fun n => transform (cascade n) t) atTop (𝓝 (frequencyLimit t)) := by
  simp_rw [cascade_transform]
  exact (factor_product.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)).const_mul _

private theorem frequency_refinement (t : ℝ) :
    frequencyLimit (2 * t) = m₀ t * frequencyLimit t := by
  have h := (filter_product.tendstoLocallyUniformlyOn.tendsto_at (mem_univ (2 * t))).comp
    (tendsto_add_atTop_nat 1)
  have h' := (filter_product.tendstoLocallyUniformlyOn.tendsto_at (mem_univ t)).const_mul (m₀ t)
  apply tendsto_nhds_unique _ h'
  change Tendsto (fun n : ℕ => partialProduct m₀ (n + 1) (2 * t)) atTop _ at h
  simp_rw [partialProduct_head, show 2 * t / 2 = t by ring] at h
  exact h

@[simp] private theorem frequencyLimit_zero : frequencyLimit 0 = 1 := by
  have ha : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast a_add_b
  simp [frequencyLimit, factorLimit, lowPassFactor, ha]

private theorem frequencyLimit_int {k : ℤ} (hk : k ≠ 0) : frequencyLimit k = 0 := by
  simp [frequencyLimit, box_transform_int hk]

private theorem integrable_decay (C : ℝ) :
    Integrable (fun (t : ℝ) => C * (1 + |t|) ^ (-decayExponent)) := by
  have h : (Module.finrank ℝ ℝ : ℝ) < decayExponent := by
    simpa using decayExponent_gt_one
  simpa only [Real.norm_eq_abs] using ((integrable_one_add_norm (μ := volume) h).const_mul C)

private theorem frequencyLimit_bound {C : ℝ}
    (hC : ∀ n t, ‖transform (cascade n) t‖ ≤ C * (1 + |t|) ^ (-decayExponent))
    (t : ℝ) : ‖frequencyLimit t‖ ≤ C * (1 + |t|) ^ (-decayExponent) :=
  le_of_tendsto (cascade_limit t).norm (Eventually.of_forall fun n => hC n t)

private theorem inverse_difference {g f : ℝ → ℂ} (hg : Integrable g) (hf : Integrable f)
    (x : ℝ) : dist ((𝓕⁻ g) x) ((𝓕⁻ f) x) ≤ ∫ t, ‖g t - f t‖ := by
  have h : (𝓕⁻ g) x - (𝓕⁻ f) x = (𝓕⁻ (g - f)) x := by
    simp only [Real.fourierInv_eq_fourier_neg, Real.fourier_eq]
    simpa only [Pi.sub_apply, smul_sub] using
      (integral_sub ((Real.fourierIntegral_convergent_iff (-x)).2 hg)
        ((Real.fourierIntegral_convergent_iff (-x)).2 hf)).symm
  rw [dist_eq_norm, h, Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ _

-- The L¹ error on the frequency side bounds the spatial error after inversion.
private theorem cascade_uniform :
    TendstoUniformly cascade (fun x => ((𝓕⁻ frequencyLimit) x).re) atTop := by
  obtain ⟨_, C, _, hC⟩ := cascade_decay
  have hbound := integrable_decay C
  have hF (n : ℕ) : Integrable (transform (cascade n)) :=
    hbound.mono' (transform_continuous
      (integrable_of_support (cascade_continuous n) (cascade_support n))).aestronglyMeasurable
      (Eventually.of_forall (hC n))
  have hlim : Integrable frequencyLimit :=
    hbound.mono' frequencyLimit_continuous.aestronglyMeasurable
      (Eventually.of_forall (frequencyLimit_bound hC))
  have hD : Tendsto (fun n => ∫ t, ‖transform (cascade n) t - frequencyLimit t‖) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence
      (F := fun n t => ‖transform (cascade n) t - frequencyLimit t‖) (f := fun _ => (0 : ℝ))
      (fun t : ℝ => 2 * (C * (1 + |t|) ^ (-decayExponent)))
      (fun n => ((hF n).aestronglyMeasurable.sub hlim.aestronglyMeasurable).norm)
      (hbound.const_mul 2)
      (fun n => Eventually.of_forall fun t => by
        rw [norm_norm]
        have h := norm_sub_le (transform (cascade n) t) (frequencyLimit t)
        linarith [hC n t, frequencyLimit_bound hC t])
      (Eventually.of_forall fun t => by
        simpa using ((cascade_limit t).sub (tendsto_const_nhds (x := frequencyLimit t))).norm)
    simpa using h
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 hD).2 _ hε] with n hn x
  have hEq := (continuous_ofReal (cascade_continuous n)).fourierInv_fourier_eq
    (integrable_of_support (cascade_continuous n) (cascade_support n)) (hF n)
  have hx : (𝓕⁻ (transform (cascade n))) x = (cascade n x : ℂ) := congrFun hEq x
  apply lt_of_le_of_lt _ hn
  have hI := inverse_difference hlim (hF n) x
  rw [hx] at hI
  simp only [norm_sub_rev (frequencyLimit _) (transform (cascade n) _)] at hI
  refine le_trans ?_ hI
  rw [dist_eq_norm, Real.norm_eq_abs, dist_eq_norm]
  simpa only [Complex.sub_re, Complex.ofReal_re] using
    Complex.abs_re_le_norm ((𝓕⁻ frequencyLimit) x - (cascade n x : ℂ))

private theorem support_uniform_limit {f : ℝ → ℝ} (h : TendstoUniformly cascade f atTop) :
    Function.support f ⊆ Icc 0 3 := by
  intro x hx
  by_contra hn
  apply hx
  apply tendsto_nhds_unique (h.tendsto_at x)
  convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)) using 1
  exact funext fun n => by by_contra hne; exact hn (cascade_support n hne)

private theorem transform_uniform_limit {f : ℝ → ℝ}
    (h : TendstoUniformly cascade f atTop) (hf : Continuous f)
    (t : ℝ) : Tendsto (fun n => transform (cascade n) t) atTop (𝓝 (transform f t)) := by
  have hfi := integrable_of_support hf (support_uniform_limit h)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε / 4) (by positivity)] with n hn
  have hci := integrable_of_support (cascade_continuous n) (cascade_support n)
  have hd : (fun x : ℝ => (cascade n x - f x : ℝ)) =
      (fun x : ℝ => (1 : ℝ) * cascade n x + (-1 : ℝ) * f x) := by
    ext x
    ring
  have htrans : transform (fun x => cascade n x - f x) t =
      transform (cascade n) t - transform f t := by
    rw [hd, transform_combination hci hfi]
    push_cast
    ring
  rw [dist_eq_norm, ← htrans]
  refine (Real.norm_fourier_le_integral_norm _ _).trans_lt ?_
  simp only [Complex.norm_real, Real.norm_eq_abs]
  have hzero : ∀ x ∉ Icc (0 : ℝ) 3, |cascade n x - f x| = 0 := by
    intro x hx
    have h₁ : cascade n x = 0 := by by_contra hh; exact hx (cascade_support n hh)
    have h₂ : f x = 0 := by by_contra hh; exact hx (support_uniform_limit h hh)
    simp [h₁, h₂]
  have hInt : Integrable (fun x => |cascade n x - f x|) := by
    simpa only [Pi.sub_apply, Complex.norm_real, ← Complex.ofReal_sub, Real.norm_eq_abs] using
      (hci.sub hfi).norm
  have hInd : (fun x => |cascade n x - f x|) =
      (Icc (0 : ℝ) 3).indicator (fun x => |cascade n x - f x|) :=
    (Set.indicator_eq_self.2 fun x hx => by by_contra hn; exact hx (hzero x hn)).symm
  calc
    (∫ x, |cascade n x - f x|) = ∫ x in Icc (0 : ℝ) 3, |cascade n x - f x| := by
      rw [← integral_indicator measurableSet_Icc, ← hInd]
    _ ≤ ∫ _ in Icc (0 : ℝ) 3, ε / 4 := by
      apply setIntegral_mono_on hInt.integrableOn
        (integrableOn_const (C := ε / 4) measure_Icc_lt_top.ne) measurableSet_Icc
      intro x _
      simpa [Real.dist_eq, abs_sub_comm] using (hn x).le
    _ < ε := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
      linarith

/-- The real uniform limit of the signed box cascade, with its support,
normalization, refinement, and locally uniform Fourier product. -/
theorem scaling_exists : ∃ φ : ℝ → ℝ, IsScalingFunction φ := by
  let φ : ℝ → ℝ := fun x => ((𝓕⁻ frequencyLimit) x).re
  have h : TendstoUniformly cascade φ atTop := cascade_uniform
  have hc : Continuous φ := h.continuous (Frequently.of_forall cascade_continuous)
  have hs := support_uniform_limit h
  have hcompact := compactSupport_of_support hs
  have hF : transform φ = frequencyLimit :=
    funext fun t => tendsto_nhds_unique (transform_uniform_limit h hc t) (cascade_limit t)
  have hm : (∫ x, φ x) = 1 := by
    have h₁ : transform φ 0 = 1 := by rw [hF, frequencyLimit_zero]
    rw [transform_eq_integral] at h₁
    simp only [mul_zero, phase_zero, one_mul] at h₁
    rw [integral_complex_ofReal] at h₁
    exact_mod_cast h₁
  have hp : TendstoLocallyUniformly (partialProduct m₀) (transform φ) atTop := hF ▸ filter_product
  obtain ⟨hα, C, hC, hbound⟩ := cascade_decay
  refine ⟨φ, hc, hs, hc.integrable_of_hasCompactSupport hcompact,
    hc.memLp_of_hasCompactSupport hcompact, hm, h, hp, ?_, ?_, hα, C, hC, ?_⟩
  · intro t
    exact (congrFun hF (2 * t)).trans ((frequency_refinement t).trans
      (congrArg (m₀ t * ·) (congrFun hF t).symm))
  · intro k hk
    exact (congrFun hF k).trans (frequencyLimit_int hk)
  · intro t
    change ‖transform φ t‖ ≤ _
    rw [hF]
    exact frequencyLimit_bound hbound t

end

end AN06.Wavelets.Daubechies

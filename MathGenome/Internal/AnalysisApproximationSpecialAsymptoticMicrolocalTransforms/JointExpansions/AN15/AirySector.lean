import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AirySector
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.AiryVertical
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Complex MeasureTheory Filter
open scoped Real
namespace JointExpansions.AN15.Airy

private def M (c : ℝ) (n : ℕ) :=
  ∫ x : ℝ, |x|^n * Real.exp (-c * x^2)

private lemma paired {c q : ℝ} (hc : 0 < c) (hq : 0 < q) (n : ℕ)
    {f : ℝ → ℂ} (hf : Integrable f)
    (h : ∀ x, ‖f x + f (-x)‖ ≤ 2 * (|x|^n * Real.exp (-(c*q^2)*x^2))) :
    ‖∫ x, f x‖ ≤ M c n / q^(n+1) := by
  have hi : Integrable (fun x : ℝ => |x|^n * Real.exp (-(c*q^2)*x^2)) := by
    simpa [Real.rpow_natCast, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)] using
      (integrable_rpow_mul_exp_neg_mul_sq (show 0 < c*q^2 by positivity)
        (show -1 < (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])).abs
  have he := Measure.integral_comp_mul_left
    (fun x : ℝ => |x|^n * Real.exp (-c*x^2)) q
  simp only [abs_mul, abs_of_pos hq, mul_pow, show ∀ x : ℝ, -c*(q^2*x^2) = -(c*q^2)*x^2
    from fun x => by ring, mul_assoc (q^n), integral_const_mul,
    abs_of_pos (inv_pos.mpr hq), smul_eq_mul] at he
  have hb := norm_integral_le_of_norm_le (f := fun x => f x + f (-x))
    (hi.const_mul 2) (Eventually.of_forall h)
  rw [integral_add hf hf.comp_neg, integral_neg_eq_self, ← two_mul, norm_mul, Complex.norm_two,
    integral_const_mul] at hb
  apply (mul_le_mul_iff_right₀ (show 0 < (2:ℝ) by norm_num)).mp
  refine hb.trans (le_of_eq ?_)
  congr 1
  unfold M
  rw [pow_succ q n]
  field_simp at he ⊢
  exact he

private def G (a : ℂ) (s : ℝ) := exp (-a * (s : ℂ)^2)
private def U (s : ℝ) := exp (I * ↑(s^3 / 3 : ℝ))

private lemma ub (s : ℝ) : ‖U s - 1‖ ≤ |s|^3 := by
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith [pow_nonneg (abs_nonneg s) 3]

private lemma gb {a : ℂ} {c q : ℝ} (ha : c*q^2 ≤ a.re) (s : ℝ) :
    ‖G a s‖ ≤ Real.exp (-(c*q^2)*s^2) := by
  rw [G, norm_exp, ← ofReal_pow, mul_re, neg_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ha) (sq_nonneg _))

private lemma v0 (a : ℂ) (s : ℝ) : verticalMoment a 0 s = G a s * U (-s) := by
  unfold verticalMoment G U
  rw [pow_zero, one_mul, ← exp_add]
  push_cast
  congr 1
  ring

private lemma ug (s : ℝ) : U s * U (-s) = 1 := by
  unfold U
  rw [← exp_add]
  push_cast
  ring_nf
  simp

private lemma err0 {a : ℂ} {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (ha : c*q^2 ≤ a.re) :
    ‖(∫ s, verticalMoment a 0 s) - ∫ s, G a s‖ ≤ M c 6 / q^7 := by
  have hp : 0 < a.re := lt_of_lt_of_le (by positivity) ha
  have hv := verticalMoment_integrable a hp 0 (by decide)
  have hg : Integrable (G a) := integrable_cexp_neg_mul_sq hp
  rw [← integral_sub hv hg]
  apply paired hc hq 6 (hv.sub hg)
  intro s
  simp only [Pi.sub_apply, v0, neg_neg, show G a (-s) = G a s by simp [G]]
  have hu := ug s
  rw [show G a s * U (-s) - G a s + (G a s * U s - G a s) =
    -((U s - 1) * (U (-s) - 1) * G a s) by linear_combination G a s * hu,
    norm_neg, norm_mul, norm_mul]
  have h := ub (-s)
  rw [abs_neg] at h
  refine (mul_le_mul (mul_le_mul (ub s) h (norm_nonneg _) (by positivity))
    (gb ha s) (norm_nonneg _) (by positivity)).trans ?_
  rw [← pow_add]
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

private lemma err1 {a : ℂ} {c q : ℝ} (hc : 0 < c) (hq : 0 < q)
    (ha : c*q^2 ≤ a.re) :
    ‖(∫ s, verticalMoment a 1 s) + a * ∫ s, verticalMoment a 0 s‖ ≤ M c 4 / q^5 := by
  have hp : 0 < a.re := lt_of_lt_of_le (by positivity) ha
  have hv := verticalMoment_integrable a hp 1 (by decide)
  have hw := (verticalMoment_integrable a hp 0 (by decide)).const_mul a
  rw [← integral_const_mul, ← integral_add hv hw]
  apply paired hc hq 4 (hv.add hw)
  intro s
  have e (t : ℝ) : verticalMoment a 1 t = -(a+t*I)*verticalMoment a 0 t := by
    simp [verticalMoment]
  simp only [Pi.add_apply, e, v0, neg_neg, show G a (-s) = G a s by simp [G], ofReal_neg]
  convert_to ‖(s : ℂ)*I * ((U s - 1) - (U (-s) - 1)) * G a s‖ ≤ _ using 2
  · congr 1
    ring
  rw [norm_mul, norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
  have h := ub (-s)
  rw [abs_neg] at h
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (ub s) h)) (abs_nonneg s))
      (gb ha s) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  ring

private lemma gaussian_main {z : ℂ} (hz : z ∈ slitPlane) :
    (∫ s, G z.sqrt s) = (Real.sqrt π : ℂ) * z ^ (-(1/4) : ℂ) := by
  have hp := sqrt_re_pos hz
  have hn : z.sqrt ≠ 0 := by intro h; simp [h] at hp
  have hπ := Real.pi_pos
  have hπ' := ofReal_ne_zero.mpr hπ.ne'
  have h1 : (log z * (2:ℂ)⁻¹).im = z.arg / 2 := by simp [div_eq_mul_inv]; exact log_im _
  have h2 : z.sqrt ^ (-(1/2) : ℂ) = z ^ (-(1/4) : ℂ) := by
    rw [Complex.sqrt, ← cpow_mul _ (by rw [h1]; linarith [neg_pi_lt_arg z])
      (by rw [h1]; linarith [arg_le_pi z])]
    norm_num
  unfold G
  rw [integral_gaussian_complex hp, ← h2, div_eq_mul_inv,
    cpow_def_of_ne_zero (mul_ne_zero hπ' (inv_ne_zero hn)),
    log_ofReal_mul hπ (inv_ne_zero hn), log_inv _ (slitPlane_arg_ne_pi
      (mem_slitPlane_iff.mpr (.inl hp))), add_mul, exp_add,
    Real.sqrt_eq_rpow, ofReal_cpow hπ.le, cpow_def_of_ne_zero hπ',
    cpow_def_of_ne_zero hn, ofReal_log hπ.le]
  push_cast
  ring_nf

private lemma geometry {δ : ℝ} (hd : 0 < δ) {z : ℂ} (hs : |z.arg| ≤ π - δ) :
    Real.cos ((π-δ)/2) * (‖z‖ ^ (1/4 : ℝ))^2 ≤ z.sqrt.re ∧
    ‖z.sqrt‖ = (‖z‖ ^ (1/4 : ℝ))^2 := by
  have he : (‖z‖ ^ (1/4 : ℝ))^2 = ‖z‖ ^ (1/2 : ℝ) := by
    rw [← Real.rpow_mul_natCast (norm_nonneg z)]
    norm_num
  rw [he, Complex.sqrt, show (2:ℂ)⁻¹ = ↑(1/2 : ℝ) by push_cast; ring,
    cpow_ofReal_re, norm_cpow_real, mul_comm (Real.cos _)]
  refine ⟨mul_le_mul_of_nonneg_left ?_ (by positivity), rfl⟩
  rw [← Real.cos_abs (z.arg * _), abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) (by linarith)

private lemma relative {a g v w : ℂ} {p q A B : ℝ} (hp : 0 < p) (hq : 0 < q)
    (ha : ‖a‖ = q^2) (hg : ‖g‖ = p/q)
    (h0 : ‖v-g‖ ≤ A/q^7) (h1 : ‖w+a*v‖ ≤ B/q^5) :
    ∃ e d : ℂ, ‖e‖ ≤ ((|A|+|B|+1)/p) * (q^6)⁻¹ ∧
      ‖d‖ ≤ ((|A|+|B|+1)/p) * (q^6)⁻¹ ∧
      v = g * (1+e) ∧ w = -(a*g) * (1+d) := by
  have hn : g ≠ 0 := norm_pos_iff.mp (by rw [hg]; positivity)
  have han : a ≠ 0 := norm_pos_iff.mp (by rw [ha]; positivity)
  let e := (v-g)/g
  let b := (w+a*v)/(a*g)
  have he : ‖e‖ ≤ (|A|/p)*(q^6)⁻¹ := by
    unfold e
    rw [norm_div, hg]
    refine (div_le_div_of_nonneg_right h0 (by positivity)).trans ?_
    field_simp
    exact le_abs_self _
  have hb : ‖b‖ ≤ (|B|/p)*(q^6)⁻¹ := by
    unfold b
    rw [norm_div, norm_mul, hg, ha]
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
    field_simp
    exact le_abs_self _
  refine ⟨e, e-b, he.trans ?_, (norm_sub_le _ _).trans ((add_le_add he hb).trans ?_), ?_, ?_⟩
  · gcongr
    linarith [abs_nonneg B]
  · rw [← add_mul, ← add_div]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hp.le) (by positivity)
  · unfold e
    field_simp
    <;> ring
  · unfold e b
    field_simp
    <;> ring

private lemma normalize (x u e : ℂ) :
    x / (2 * π) * (↑(Real.sqrt π) * u * (1 + e)) =
    u / (2 * Real.sqrt π) * x * (1+e) := by
  have hp : (Real.sqrt π : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have he : (↑(Real.sqrt π) : ℂ)^2 = π := by
    rw [← ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [← he]
  field_simp

theorem Ai_sector :
  ∀ δ : ℝ, 0 < δ → δ < π →
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ z : ℂ, |z.arg| ≤ π - δ → R ≤ ‖z‖ →
      ∃ e d : ℂ, ‖e‖ ≤ C * ‖z‖ ^ (-(3/2) : ℝ) ∧ ‖d‖ ≤ C * ‖z‖ ^ (-(3/2) : ℝ) ∧
        Ai z = z ^ (-(1/4) : ℂ) / (2 * Real.sqrt π) *
          exp (-2 * z ^ (3/2 : ℂ) / 3) * (1 + e) ∧
        deriv Ai z = -z ^ (1/4 : ℂ) / (2 * Real.sqrt π) *
          exp (-2 * z ^ (3/2 : ℂ) / 3) * (1 + d) := by
  intro δ hd hd'
  let c := Real.cos ((π-δ)/2)
  have hc : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hp : 0 < Real.sqrt π := by positivity
  refine ⟨(|M c 6| + |M c 4| + 1) / Real.sqrt π, 1, by positivity, by norm_num, ?_⟩
  intro z hs hr
  have hpos : 0 < ‖z‖ := by linarith
  have hn := norm_pos_iff.mp hpos
  have hz : z ∈ slitPlane := mem_slitPlane_iff_arg.mpr
    ⟨ne_of_lt (by linarith [le_abs_self z.arg]), hn⟩
  let q := ‖z‖ ^ (1/4 : ℝ)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨ha, hnorm⟩ := geometry hd hs
  have hg : ‖∫ s, G z.sqrt s‖ = Real.sqrt π / q := by
    rw [gaussian_main hz, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hp,
      cpow_neg, norm_inv, show (1/4:ℂ) = ↑(1/4:ℝ) by push_cast; ring,
      norm_cpow_real, div_eq_mul_inv (Real.sqrt π) q]
  obtain ⟨e,d,he,hd0,hv,hw⟩ := relative hp hq hnorm hg (err0 hc hq ha) (err1 hc hq ha)
  have hpow : ‖z‖ ^ (-(3/2) : ℝ) = (q^6)⁻¹ := by
    unfold q
    rw [Real.rpow_neg hpos.le, ← Real.rpow_mul_natCast hpos.le]
    norm_num
  rw [hpow]
  refine ⟨e,d,he,hd0,?_ ,?_⟩ <;>
    have h3 : z.sqrt^3 = z ^ (3/2 : ℂ) := by
      rw [Complex.sqrt, ← cpow_mul_nat]
      norm_num
  · have h := Ai_vertical z hz 0 (by decide)
    rw [iteratedDeriv_zero, h3, hv, gaussian_main hz, normalize] at h
    exact h
  · have h := Ai_vertical z hz 1 (by decide)
    have ht : -(z.sqrt * ∫ s, G z.sqrt s) = ↑(Real.sqrt π) * -z ^ (1/4 : ℂ) := by
      rw [gaussian_main hz, mul_left_comm, Complex.sqrt, ← cpow_add _ _ hn]
      ring_nf
    rw [iteratedDeriv_one, h3, hw, ht, normalize] at h
    exact h

end JointExpansions.AN15.Airy
